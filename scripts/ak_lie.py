"""Section 4: the Allison-Kantor Lie algebra K(A) of every algebra of Theorem 7, computed exactly.

K(A) = S~ + A~ + Instr(A) + A + S (degrees -2..2), with
  V_{x,y} z = (x ybar) z + (z ybar) x - (z xbar) y,   psi(x,y) = x ybar - y xbar,
  Instr(A) = span of the pairs (V_{x,y}, V_{x,y}^eps = -V_{y,x})  (acting on A and on A~),
  [x, y] = psi(x,y) (in S),  [x~, y~] = psi(x,y)~,  [x, y~] = (V_{x,y}, -V_{y,x}),
  [s, y~] = s y,  [s~, y] = (s y)~,  [s, t~] = 1/2 (V_{1,ts} - V_{s,t}, -V_{ts,1} + V_{t,s}),
  [T, x] = T x,  [T, x~] = (T^eps x)~,  [T, s] = 1/2 (psi(T s, 1) + psi(s, T 1)),
  [T, s~] = 1/2 (psi(T^eps s, 1) + psi(s, T^eps 1))~,  [T, T'] = commutator of pairs.
The brackets of degree +-1 with +-1 force the others by the Jacobi identity; this script checks
the Jacobi identity of the result, and computes dim K, the Killing form, semisimplicity and the
rank (dimension of the centralizer of a generic element).

Run: python -I scripts/ak_lie.py   (writes scripts/ak_lie.json)
"""
import os, json, random, itertools
import sympy as sp
import importlib.util
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("inv", os.path.join(here, "invariants_data.py"))
inv = importlib.util.module_from_spec(spec); spec.loader.exec_module(inv)
Tab, al = inv.T, inv.al
R = sp.Rational


def build(c, s):
    n = 4
    def mul(x, y):
        return [sum(x[i] * y[j] * c[i][j][k] for i in range(n) for j in range(n)) for k in range(n)]
    def bar(x): return [s[i] * x[i] for i in range(n)]
    def add(*vs): return [sum(t) for t in zip(*vs)]
    def sc(a, x): return [a * t for t in x]
    def E(i): v = [0] * n; v[i] = 1; return v
    def V(x, y, z): return add(mul(mul(x, bar(y)), z), mul(mul(z, bar(y)), x), sc(-1, mul(mul(z, bar(x)), y)))
    def psi(x, y): return add(mul(x, bar(y)), sc(-1, mul(y, bar(x))))
    def Vop(x, y): return sp.Matrix(n, n, lambda i, j: V(x, y, E(j))[i])
    one = E(0)
    Sb = [E(i) for i in range(n) if s[i] == -1]          # basis of S (coordinate vectors)
    ns = len(Sb)
    # Instr: pairs (T, Teps) as 2n^2 vectors
    def pair(T, Te): return list(T) + list(Te)
    gens = [pair(Vop(E(i), E(j)), -Vop(E(j), E(i))) for i in range(n) for j in range(n)]
    # also check eps well defined: rank of first halves = rank of pairs
    G = sp.Matrix(gens)
    rT = sp.Matrix([g[:n * n] for g in gens]).rank()
    rP = G.rank()
    # choose basis rows greedily
    basis = []
    for g in gens:
        M = sp.Matrix(basis + [g])
        if M.rank() > len(basis):
            basis.append(g)
    B = sp.Matrix(basis).T                      # 2n^2 x d0
    d0 = len(basis)
    def coords0(p):
        sol = B.solve_least_squares(sp.Matrix(p)) if False else None
        x = sp.symbols("q0:%d" % d0)
        sol = sp.linsolve((B, sp.Matrix(p)), *x)
        (t,) = sol
        return list(t)
    def unpair(p):
        return sp.Matrix(n, n, p[:n * n]), sp.Matrix(n, n, p[n * n:])
    def sco(v):  # S-coordinates of a skew vector
        assert all(v[i] == 0 for i in range(n) if s[i] == 1), v
        return [v[i] for i in range(n) if s[i] == -1]
    def sfrom(cs):
        v = [0] * n; k = 0
        for i in range(n):
            if s[i] == -1: v[i] = cs[k]; k += 1
        return v
    # global basis order: S~ (ns), A~ (n), L0 (d0), A (n), S (ns)
    off = {"Sm": 0, "Am": ns, "L0": ns + n, "Ap": ns + n + d0, "Sp": ns + 2 * n + d0}
    D = 2 * ns + 2 * n + d0
    def emb(part, cs):
        v = [0] * D
        for k, t in enumerate(cs): v[off[part] + k] = t
        return v
    def split(v):
        return (v[0:ns], v[ns:ns + n], v[ns + n:ns + n + d0], v[ns + n + d0:ns + 2 * n + d0], v[ns + 2 * n + d0:])
    def Tof(q):  # pair from L0 coords
        p = B * sp.Matrix(q)
        return unpair(list(p))
    def brk(u, w):
        sm, am, q, ap, sp_ = split(u)
        tm, bm, r, bp, tp = split(w)
        res = [0] * D
        def acc(v):
            for k in range(D): res[k] += v[k]
        Tu, Tue = Tof(q) if any(q) else (sp.zeros(n), sp.zeros(n))
        Tw, Twe = Tof(r) if any(r) else (sp.zeros(n), sp.zeros(n))
        Sm1, Sp1, Sm2, Sp2 = sfrom(sm), sfrom(sp_), sfrom(tm), sfrom(tp)
        # degree +-1 with +-1
        if any(ap) and any(bp): acc(emb("Sp", sco(psi(ap, bp))))
        if any(am) and any(bm): acc(emb("Sm", sco(psi(am, bm))))
        if any(ap) and any(bm):
            acc(emb("L0", coords0(pair(Vop(ap, bm), -Vop(bm, ap)))))
        if any(am) and any(bp):
            acc([-t for t in emb("L0", coords0(pair(Vop(bp, am), -Vop(am, bp))))])
        # S with A~ / S~ with A
        if any(sp_) and any(bm): acc(emb("Ap", mul(Sp1, bm)))
        if any(tp) and any(am): acc([-t for t in emb("Ap", mul(Sp2, am))])
        if any(sm) and any(bp): acc(emb("Am", mul(Sm1, bp)))
        if any(tm) and any(ap): acc([-t for t in emb("Am", mul(Sm2, ap))])
        # S with S~
        def sst(sv, tv):
            ts = mul(tv, sv)
            T = sp.Matrix(Vop(one, ts)) - Vop(sv, tv)
            Te = -Vop(ts, one) + Vop(tv, sv)
            return [R(1, 2) * t for t in coords0(pair(T, Te))]
        if any(sp_) and any(tm): acc(emb("L0", sst(Sp1, Sm2)))
        if any(tp) and any(sm): acc([-t for t in emb("L0", sst(Sp2, Sm1))])
        # L0 actions
        def act(T, Te, part, vec, sign):
            if part == "Ap": out = emb("Ap", list(T * sp.Matrix(vec)))
            elif part == "Am": out = emb("Am", list(Te * sp.Matrix(vec)))
            elif part == "Sp":
                sv = sfrom(vec)
                out = emb("Sp", sco([R(1, 2) * t for t in add(psi(list(T * sp.Matrix(sv)), one), psi(sv, list(T * sp.Matrix(one))))]))
            else:
                sv = sfrom(vec)
                out = emb("Sm", sco([R(1, 2) * t for t in add(psi(list(Te * sp.Matrix(sv)), one), psi(sv, list(Te * sp.Matrix(one))))]))
            acc([sign * t for t in out])
        if any(q):
            for part, vec in (("Ap", bp), ("Am", bm), ("Sp", tp), ("Sm", tm)):
                if any(vec): act(Tu, Tue, part, vec, 1)
        if any(r):
            for part, vec in (("Ap", ap), ("Am", am), ("Sp", sp_), ("Sm", sm)):
                if any(vec): act(Tw, Twe, part, vec, -1)
        if any(q) and any(r):
            C = list(Tu * Tw - Tw * Tu) + list(Tue * Twe - Twe * Tue)
            acc(emb("L0", coords0(C)))
        return [sp.nsimplify(sp.expand(t)) for t in res]
    basisK = [[1 if k == m else 0 for k in range(D)] for m in range(D)]
    C = [[brk(basisK[a], basisK[b]) for b in range(D)] for a in range(D)]
    return dict(D=D, d0=d0, ns=ns, rT=rT, rP=rP, C=C)


def analyse(K):
    D, C = K["D"], K["C"]
    def br(u, w):
        out = [0] * D
        for a in range(D):
            if u[a] == 0: continue
            for b in range(D):
                if w[b] == 0: continue
                f = u[a] * w[b]
                for k in range(D): out[k] += f * C[a][b][k]
        return out
    # Jacobi on basis
    bad = 0
    E = [[1 if k == m else 0 for k in range(D)] for m in range(D)]
    for a, b, cc in itertools.combinations(range(D), 3):
        j = [sp.expand(x + y + z) for x, y, z in zip(br(br(E[a], E[b]), E[cc]), br(br(E[b], E[cc]), E[a]), br(br(E[cc], E[a]), E[b]))]
        if any(t != 0 for t in j): bad += 1
    anti = sum(1 for a in range(D) for b in range(D) if any(sp.expand(C[a][b][k] + C[b][a][k]) != 0 for k in range(D)))
    ad = [sp.Matrix(D, D, lambda k, b: C[a][b][k]) for a in range(D)]
    Kil = sp.Matrix(D, D, lambda a, b: (ad[a] * ad[b]).trace())
    rk = Kil.rank(simplify=True)
    # rank = dim centralizer of a random element (generic)
    random.seed(1)
    x = [random.randint(-50, 50) for _ in range(D)]
    adx = sum((x[a] * ad[a] for a in range(D)), sp.zeros(D))
    cent = D - adx.rank()
    return dict(jacobi_bad=bad, anti_bad=anti, killing_rank=rk, semisimple=(rk == D), rank=cent)


if __name__ == "__main__":
    import sys
    names = sys.argv[1:] or sorted(Tab)
    out = {}
    path = os.path.join(here, "ak_lie.json")
    if os.path.exists(path): out = json.load(open(path))
    for nm in names:
        h, c, s = Tab[nm]
        if nm == "A14":
            c = [[[sp.sympify(x).subs(al, 3) for x in r] for r in q] for q in c]
        K = build(c, s)
        res = analyse(K)
        res.update(dimK=K["D"], instr=K["d0"], eps_ok=(K["rT"] == K["rP"]))
        out[nm] = res
        print(nm, res, flush=True)
        json.dump(out, open(path, "w"), indent=1)
