"""Explicit isomorphisms K(J06), K(A21) -> sl_4, K(S05) -> sp_6 and Chevalley generators of K(A24)
(type G2), computed in exact rational arithmetic from the kernel-checked tables in
Structurable/AKData/*.lean.

Method: find a split Cartan subalgebra H (ad-diagonalizable elements with rational eigenvalues),
the root decomposition, simple roots, Chevalley generators e_i, f_i, h_i; do the same in the matrix
algebra; match the Cartan matrices; extend the map on generators along iterated brackets; check
that the result is a Lie isomorphism on all basis pairs.

Usage: python -I -X utf8 scripts/lie_iso.py   (writes scripts/lie_iso.json)
"""
import itertools, json, re, sys, os
from fractions import Fraction as Fr
import sympy as sp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load_tab(name):
    src = open(os.path.join(ROOT, 'Structurable', 'AKData', name + '.lean'), encoding='utf8').read()
    m = re.search(r'def %s_tab : Tab (\d+) where\s*T₀ := (.*?)\n\s*T₁ := (.*?)\n\s*den := (\d+)' % name,
                  src, re.S)
    n = int(m.group(1)); T0 = eval(m.group(2).replace('![', '['))
    assert 'fun _ _ => []' in m.group(3), 'T1 must be empty'
    den = int(m.group(4))
    c = [[[G(0)] * n for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            if a < b:
                for (k, v) in T0[a][b]:
                    c[a][b][k] += Fr(v, den); c[b][a][k] -= Fr(v, den)
    return n, c, T0, den


class G:
    """Gaussian rational a + b i."""
    __slots__ = ('a', 'b')
    def __init__(self, a, b=0):
        if isinstance(a, G): a, b = a.a, a.b
        self.a = Fr(a); self.b = Fr(b)
    def __add__(s, o): o = G(o); return G(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return G(-s.a, -s.b)
    def __sub__(s, o): o = G(o); return G(s.a - o.a, s.b - o.b)
    def __rsub__(s, o): return G(o) - s
    def __mul__(s, o): o = G(o); return G(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = G(o); n = o.a * o.a + o.b * o.b
        return s * G(o.a / n, -o.b / n)
    def __rtruediv__(s, o): return G(o) / s
    def __eq__(s, o): o = G(o); return s.a == o.a and s.b == o.b
    def __hash__(s): return hash((s.a, s.b))
    def __bool__(s): return s.a != 0 or s.b != 0
    def sym(s): return sp.Rational(s.a.numerator, s.a.denominator) + sp.I * sp.Rational(s.b.numerator, s.b.denominator)
    def __repr__(s): return '(%s+%si)' % (s.a, s.b)


def S(x): return x.sym() if isinstance(x, G) else sp.Rational(Fr(x).numerator, Fr(x).denominator)


def toG(x):
    x = sp.nsimplify(sp.expand(x)); re_, im_ = x.as_real_imag()
    re_ = sp.Rational(re_); im_ = sp.Rational(im_)
    return G(Fr(int(re_.p), int(re_.q)), Fr(int(im_.p), int(im_.q)))

class Lie:
    """A Lie algebra on Q^n given by brackets of basis vectors."""
    def __init__(self, n, br):
        self.n = n; self.br = br  # br(a, b) -> list of Fractions

    def bracket(self, x, y):
        r = [G(0)] * self.n
        for a in range(self.n):
            if x[a] == 0: continue
            for b in range(self.n):
                if y[b] == 0: continue
                cab = self.br(a, b)
                s = x[a] * y[b]
                for k in range(self.n):
                    if cab[k]: r[k] += s * cab[k]
        return r

    def ad(self, x):
        cols = [self.bracket(x, [Fr(int(i == j)) for i in range(self.n)]) for j in range(self.n)]
        return sp.Matrix(self.n, self.n, lambda i, j: S(cols[j][i]))


def vec(n, d):
    v = [G(0)] * n
    for k, c in d.items(): v[k] = G(c)
    return v


def toFr(x):
    return toG(x)


def split_toral(M):
    """True if M is diagonalizable over Q."""
    if M.is_zero_matrix: return True
    x = sp.symbols('x')
    p = sp.Poly(M.charpoly(x).as_expr(), x)
    for f, _ in sp.factor_list(p.as_expr(), extension=sp.I)[1]:
        if sp.degree(f, x) > 1: return False
    ev = set(sp.roots(p).keys())
    q = sp.eye(M.shape[0])
    for e in ev: q = q * (M - e * sp.eye(M.shape[0]))
    return q.is_zero_matrix


def centralizer(L, H, adH):
    if not adH: return [vec(L.n, {i: 1}) for i in range(L.n)]
    M = sp.Matrix.vstack(*adH)
    return [[toFr(t) for t in v] for v in M.nullspace()]


def find_cartan(L, cand):
    """Greedy: extend H by small integer combinations of a basis of its centralizer."""
    H, adH = [], []
    while True:
        C = centralizer(L, H, adH)
        if len(C) == len(H): return H, adH
        found = False
        for s in range(1, 4):
            for idx in itertools.combinations(range(len(C)), s):
                for cs in itertools.product([G(1), G(-1), G(2), G(-2), G(0, 1), G(0, -1)], repeat=s):
                    if cs[0] != G(1): continue
                    h = [sum(cc * C[i][k] for cc, i in zip(cs, idx)) for k in range(L.n)]
                    A = L.ad(h)
                    if A.is_zero_matrix: continue
                    Mx = sp.Matrix([[S(v) for v in g] for g in H + [h]])
                    if Mx.rank() < len(H) + 1: continue
                    if not split_toral(A): continue
                    H.append(h); adH.append(A); found = True; break
                if found: break
            if found: break
        assert found, ('no split toral element found', len(H), len(C))


def find_cartan_old(L, cand):
    H = []
    adH = []
    for h in cand:
        if all(all(v == 0 for v in L.bracket(h, g)) for g in H):
            A = L.ad(h)
            if A.is_zero_matrix: continue
            if not split_toral(A): continue
            # linear independence
            Mx = sp.Matrix([[S(v) for v in g] for g in H + [h]])
            if Mx.rank() < len(H) + 1: continue
            # sum must stay simultaneously diagonalizable: automatic for commuting diagonalizable
            H.append(h); adH.append(A)
    return H, adH


def candidates(n, support):
    out = []
    for s in range(1, 3):
        for idx in itertools.combinations(support, s):
            for cs in itertools.product([1, -1, 2], repeat=s):
                if cs[0] < 0: continue
                out.append(vec(n, dict(zip(idx, cs))))
    return out


def root_decomp(L, H, adH):
    n = L.n
    # simultaneous eigenvectors: diagonalize a generic combination
    gen = sum((A * (7 ** i + 3 * i) for i, A in enumerate(adH)), sp.zeros(n, n))
    spaces = {}
    for ev, mult, vs in gen.eigenvects():
        V = sp.Matrix.hstack(*vs)
        # weight: action of each h on V
        w = []
        for A in adH:
            AV = A * V[:, 0]
            # eigenvalue of A on V (V is simultaneous eigenspace since generic)
            i = next(i for i in range(n) if V[i, 0] != 0)
            w.append(AV[i] / V[i, 0])
        spaces[tuple(w)] = V
    return spaces


def chevalley(L, H, adH):
    spaces = root_decomp(L, H, adH)
    r = len(H)
    zero = tuple([0] * r)
    roots = [w for w in spaces if w != zero]
    assert all(spaces[w].shape[1] == 1 for w in roots), 'root spaces not 1-dim'
    assert spaces[zero].shape[1] == r, 'Cartan not self-centralizing'
    func = [sp.Rational(1), sp.Rational(1, 101), sp.Rational(1, 10007)][:r]
    def ispos(w):
        z = sp.expand(sum(f * x for f, x in zip(func, w))); re_, im_ = z.as_real_imag()
        return re_ > 0 or (re_ == 0 and im_ > 0)
    pos = [w for w in roots if ispos(w)]
    pset = set(pos)
    simple = [a for a in pos if not any(tuple(x - y for x, y in zip(a, b)) in pset for b in pos)]
    assert len(simple) == r
    def v_of(w):
        V = spaces[w]; return [toFr(V[i, 0]) for i in range(L.n)]
    E, F, Hs = [], [], []
    for a in simple:
        e = v_of(a); f = v_of(tuple(-x for x in a))
        h = L.bracket(e, f)
        he = L.bracket(h, e)
        i = next(i for i in range(L.n) if e[i] != 0)
        lam = he[i] / e[i]  # [h,e] = lam e, want 2
        f = [x * 2 / lam for x in f]; h = L.bracket(e, f)
        E.append(e); F.append(f); Hs.append(h)
    # Cartan matrix A[i][j] = alpha_j(h_i):  [h_i, e_j] = A_ij e_j
    A = []
    for i in range(r):
        row = []
        for j in range(r):
            he = L.bracket(Hs[i], E[j]); k = next(k for k in range(L.n) if E[j][k] != 0)
            row.append(he[k] / E[j][k])
        A.append(row)
    return E, F, Hs, A


def span_words(L, gens, n):
    """BFS over iterated brackets [g, w] of generators; returns basis words and vectors."""
    basis, words = [], []
    def indep(v):
        M = sp.Matrix([[S(x) for x in b] for b in basis + [v]])
        return M.rank() == len(basis) + 1
    frontier = []
    for i, g in enumerate(gens):
        if indep(g): basis.append(g); words.append((i,)); frontier.append(((i,), g))
    while frontier and len(basis) < n:
        new = []
        for (w, v) in frontier:
            for i, g in enumerate(gens):
                u = L.bracket(g, v)
                if any(u) and indep(u):
                    basis.append(u); words.append((i,) + w); new.append(((i,) + w, u))
        frontier = new
    assert len(basis) == n, 'generators do not span'
    return words, basis


def eval_word(L, gens, w):
    v = gens[w[-1]]
    for i in reversed(w[:-1]): v = L.bracket(gens[i], v)
    return v


def matrix_lie(N, basis):
    """Lie algebra of N x N matrices spanned by `basis` (list of sympy matrices) in coordinates."""
    flat = sp.Matrix.hstack(*[sp.Matrix(B).reshape(N * N, 1) for B in basis])
    def coords(M):
        sol = flat.solve_least_squares(sp.Matrix(M).reshape(N * N, 1)) if False else None
        x = (flat.T * flat).LUsolve(flat.T * sp.Matrix(M).reshape(N * N, 1))
        assert flat * x == sp.Matrix(M).reshape(N * N, 1)
        return [toFr(t) for t in x]
    cache = {}
    def br(a, b):
        if (a, b) not in cache:
            cache[(a, b)] = coords(basis[a] * basis[b] - basis[b] * basis[a])
        return cache[(a, b)]
    return Lie(len(basis), br), coords


def unit(N, i, j):
    M = sp.zeros(N, N); M[i, j] = 1; return M


def sl_basis(N):
    B = [unit(N, i, j) for i in range(N) for j in range(N) if i != j]
    B += [unit(N, i, i) - unit(N, i + 1, i + 1) for i in range(N - 1)]
    return B


def sp_basis(l):
    """Mathlib: sp l = skew-adjoint wrt J = fromBlocks 0 (-1) 1 0 on l ⊕ l (inl first)."""
    N = 2 * l
    J = sp.zeros(N, N)
    for i in range(l): J[i, l + i] = -1; J[l + i, i] = 1
    # solve A^T J + J A = 0
    syms = sp.symbols('a0:%d' % (N * N)); A = sp.Matrix(N, N, syms)
    eqs = list(A.T * J + J * A)
    sol = sp.linsolve(eqs, syms)
    (s,) = sol
    free = sorted(set().union(*[t.free_symbols for t in s]), key=lambda z: int(str(z)[1:]))
    B = []
    for fv in free:
        B.append(sp.Matrix(N, N, [t.subs({g: (1 if g == fv else 0) for g in free}) for t in s]))
    return B, J


def build_iso(name, L, n, tgtB, N, support):
    LM, coordsM = matrix_lie(N, tgtB)
    H, adH = find_cartan(L, candidates(n, support))
    E, F, Hs, A = chevalley(L, H, adH)
    # matrix side: diagonal Cartan
    diag = [i for i, B in enumerate(tgtB) if all(B[p, q] == 0 for p in range(N) for q in range(N) if p != q)]
    HM, adHM = find_cartan(LM, candidates(len(tgtB), diag))
    EM, FM, HsM, AM = chevalley(LM, HM, adHM)
    r = len(A)
    perm = None
    for p in itertools.permutations(range(r)):
        if all(A[i][j] == AM[p[i]][p[j]] for i in range(r) for j in range(r)):
            perm = p; break
    assert perm is not None, ('Cartan matrices differ', A, AM)
    gens = E + F; gensM = [EM[perm[i]] for i in range(r)] + [FM[perm[i]] for i in range(r)]
    words, basis = span_words(L, gens, n)
    imgs = [eval_word(LM, gensM, w) for w in words]
    # phi: L -> LM in coordinates; phi(basis_k) = imgs_k ; phi(e_a) = sum ...
    Bm = sp.Matrix([[S(x) for x in b] for b in basis]).T  # n x n
    Im = sp.Matrix([[S(x) for x in b] for b in imgs]).T
    Phi = Im * Bm.inv()  # columns: phi(e_a) in LM-coords
    # check hom on all pairs
    for a in range(n):
        for b in range(n):
            lhs = Phi * sp.Matrix([S(x) for x in L.br(a, b)])
            ca = [toFr(t) for t in Phi[:, a]]; cb = [toFr(t) for t in Phi[:, b]]
            rhs = LM.bracket(ca, cb)
            assert list(lhs) == [S(x) for x in rhs], (name, a, b)
    assert Phi.det() != 0
    # matrices phi(e_a)
    mats = []
    for a in range(n):
        M = sp.zeros(N, N)
        for k in range(len(tgtB)): M += Phi[k, a] * tgtB[k]
        mats.append(M)
    print(name, 'Cartan', A, 'perm', perm, 'OK')
    return mats


def lcm_den(mats):
    d = 1
    for M in mats:
        for x in M:
            g = toG(x); d = sp.ilcm(d, g.a.denominator, g.b.denominator)
    return int(d)


def gi(x, d):
    g = toG(x * d); assert g.a.denominator == 1 and g.b.denominator == 1
    return [int(g.a), int(g.b)]


def main():
    out = {}
    for name, target in [('J06', 'sl4'), ('A21', 'sl4'), ('S05', 'sp6'), ('A24', 'g2')]:
        n, c, T0, den = load_tab(name)
        L = Lie(n, lambda a, b, c=c: c[a][b])
        sup = list(range(n))
        if target == 'sl4':
            B = sl_basis(4); N = 4
        elif target == 'sp6':
            B, J = sp_basis(3); N = 6
        else:
            H, adH = find_cartan(L, candidates(n, sup))
            E, F, Hs, A = chevalley(L, H, adH)
            print(name, 'rank', len(H), 'Cartan', A)
            out[name] = {'E': [[str(x) for x in v] for v in E], 'F': [[str(x) for x in v] for v in F],
                         'H': [[str(x) for x in v] for v in Hs], 'A': [[str(x) for x in r] for r in A]}
            continue
        mats = build_iso(name, L, n, B, N, sup)
        d = lcm_den(mats)
        P = [[[gi(M[i, j], d) for j in range(N)] for i in range(N)] for M in mats]
        # inverse on the target: psi(M) = Phi^{-1}(pi(M)), pi = projection onto the subalgebra
        flat = sp.Matrix.hstack(*[M.reshape(N * N, 1) for M in mats])  # N^2 x n
        units = []
        for i in range(N):
            for j in range(N):
                U = unit(N, i, j)
                if target == 'sl4':
                    Pm = U - (sp.Rational(1, N) * sp.eye(N) if i == j else sp.zeros(N, N))
                else:
                    Pm = (U - J.inv() * U.T * J) / 2
                x = (flat.T * flat).LUsolve(flat.T * Pm.reshape(N * N, 1))
                assert flat * x == Pm.reshape(N * N, 1)
                units.append(list(x))
        e = 1
        for col in units:
            for t in col:
                g = toG(t); e = sp.ilcm(e, g.a.denominator, g.b.denominator)
        Q = [[gi(units[i * N + j][a], e) for i in range(N) for j in range(N)] for a in range(n)]
        out[name] = {'target': target, 'n': n, 'N': N, 'd': d, 'P': P, 'e': int(e), 'Q': Q}
    json.dump(out, open(os.path.join(ROOT, 'scripts', 'lie_iso.json'), 'w'), indent=0)


if __name__ == '__main__':
    main()
