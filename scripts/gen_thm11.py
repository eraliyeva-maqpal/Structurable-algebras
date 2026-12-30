"""Generator of Theorem 11 (`Th13`, type (1,3)): Structurable/Section2Thm11.lean.

* `fromID` — from ID ≡ 0: either τ = 0 and f = -adj(M) (M the symmetric matrix of the
  unimodular product, `x × y = M(x ∧ y)`), or the product and f are given by a functional φ
  (the case τ ≠ 0 is split by the coordinate of τ that is nonzero; the paper's density argument
  is replaced by explicit polynomial certificates);
* `clsM`, `clsB` — normal forms by changes of basis of 𝒮 (congruence of M, with the factor
  det: M ↦ det(g)·g⁻ᵀMg⁻¹ for the rows g); this replaces the citation of the classification of
  3-dimensional unimodular Lie algebras [IKV19] by a proof;
* `thm11_iff`, `thm11`.
"""
import sympy as sp, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from complete_lib import *
from tabgen import *

names13 = 'a1 b1 c1 a2 b2 c2 a3 b3 c3 f22 f23 f24 f33 f34 f44'.split()
S13 = [1, -1, -1, -1]


def prod13(P, ex=None):
    a1, b1, c1, a2, b2, c2, a3, b3, c3, f22, f23, f24, f33, f34, f44 = P
    c = [[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
         [[0, 1, 0, 0], [f22, 0, 0, 0], [f23, a1, b1, c1], [f24, a2, b2, c2]],
         [[0, 0, 1, 0], [f23, -a1, -b1, -c1], [f33, 0, 0, 0], [f34, a3, b3, c3]],
         [[0, 0, 0, 1], [f24, -a2, -b2, -c2], [f34, -a3, -b3, -c3], [f44, 0, 0, 0]]]
    return [[[sp.sympify(c[i][j][k]) for k in N4] for j in N4] for i in N4]


def toP_M(m):
    m11, m12, m13, m22, m23, m33 = m
    return [m13, m23, m33, -m12, -m22, -m23, m11, m12, m13, -(m22 * m33 - m23 ** 2),
            m12 * m33 - m13 * m23, m13 * m22 - m12 * m23, -(m11 * m33 - m13 ** 2),
            m11 * m23 - m12 * m13, -(m11 * m22 - m12 ** 2)]


def toP_B(p):
    p2, p3, p4 = p
    return [-p3, p2, 0, -p4, 0, p2, 0, -p4, p3, p2 ** 2, p2 * p3, p2 * p4, p3 ** 2, p3 * p4, p4 ** 2]


EXTRA = ['u1', 'u2', 'u3', 's']
MG = Model(names13, prod13, S13, 'T13p', syms=EXTRA)
namesM = 'm11 m12 m13 m22 m23 m33'.split()
MM = Model(namesM, lambda P, ex=None: prod13(toP_M(P)), S13, 'TM', syms=EXTRA)
namesB = 'p2 p3 p4'.split()
MB = Model(namesB, lambda P, ex=None: prod13(toP_B(P)), S13, 'TB', syms=EXTRA)
SIMP = 'TM, TB, PM.toP, PB.toP, T13p, T13, prod13, P13.p, P13.q'
BK = Book(SIMP, 'c13')
G, GI = BK.G, BK.GI
q = sp.Rational
Z = sp.Integer(0)


def rows(C):
    """Rows g of the change of basis realising the congruence M ↦ det(C)⁻¹·C M Cᵀ."""
    C = sp.Matrix(C)
    g = C.inv().T
    R = sp.eye(4)
    for i in range(3):
        for j in range(3):
            R[i + 1, j + 1] = sp.simplify(g[i, j])
    return [list(R.row(i)) for i in range(4)]


def spec_final(name):
    c, s = spec_table(name)
    return (f'spec:{name}', c, s, '')


def ne_proof(hyp, old, new):
    """A proof of `new ≠ 0` from `hyp : old ≠ 0` (old/new a nonzero constant)."""
    r = sp.cancel(old / new)
    assert r.is_number and r != 0, (old, new)
    return f'(by intro h0; apply {hyp}; linear_combination ({lean_expr(r)}) * h0)'


# =============================================================================================
# Part 1: from ID ≡ 0 to the families TM / TB
# =============================================================================================
class P(Proof):
    def __init__(self, book, tab):
        super().__init__(book, tab)

    def cert(self, target, mult=False):
        """A certificate `target = Σ cᵢ·factᵢ` (cᵢ constants, or also cᵢ·var if mult)."""
        F = []
        seen = set()
        for (ijkl, m, x) in self.facts():
            key = sp.expand(x / x.as_ordered_terms()[0].as_coeff_Mul()[0])
            if key in seen:
                continue
            seen.add(key)
            F.append(((ijkl, m), x, sp.Integer(1)))
        if mult:
            S = self.tab.m.SYM
            vs = [S[v] for v in self.tab.free()]
            F = F + [(a, sp.expand(v * x), v) for (a, x, _) in F for v in vs]
        cs = sp.symbols(f'k0:{len(F)}')
        ex = sp.expand(target - sum(c * x for c, (_, x, _) in zip(cs, F)))
        allv = sorted(ex.free_symbols - set(cs), key=str)
        eqs = sp.Poly(ex, *allv).coeffs() if allv else [ex]
        sol = sp.linsolve(eqs, cs)
        if not sol:
            return None
        (s0,) = list(sol)
        s0 = [sp.sympify(v).subs({c: 0 for c in cs}) for v in s0]
        used = [(F[i], s0[i]) for i in range(len(F)) if s0[i] != 0]
        terms = []
        for ((ijkl, m), x, v), k in used:
            nm, _ = self._use(ijkl, m)
            terms.append(f'({lean_expr(k * v)}) * {nm}')
        return ' + '.join(terms) if terms else '0'

    def eqv(self, var, val):
        """var = val from a certificate."""
        S = self.tab.m.SYM
        v = self.tab.m.sympify(val)
        c = self.cert(sp.expand(S[var] - v)) or self.cert(sp.expand(S[var] - v), mult=True)
        assert c is not None, ('eqv', var, val, self.tab.lean())
        self.say(f'have e_{var} : {var} = {lean_val(v)} := by linear_combination {c}')
        self.say(f'subst {var}')
        self._set(var, v)

    def eqf(self, var, val, tau, hyp):
        """(var - val)·τ = 0 from a certificate, τ ≠ 0 by `hyp`: var = val."""
        S = self.tab.m.SYM
        v = self.tab.m.sympify(val)
        t = sp.expand(tau.xreplace({S[n]: self.tab.m.sympify(x) for n, x in zip(names13, self.tab.f)})
                      if False else tau)
        tgt = sp.expand((S[var] - v) * t)
        c = self.cert(tgt) or self.cert(tgt, mult=True)
        assert c is not None, ('eqf', var, val, t, self.tab.lean())
        self.say(f'have k_{var} : ({var} - ({lean_val(v)})) * ({lean_val(t)}) = 0 := by linear_combination {c}')
        self.say(f'have e_{var} : {var} = {lean_val(v)} := by')
        self.say(f'  rcases mul_eq_zero.1 k_{var} with h0 | h0')
        self.say(f'  · linear_combination h0')
        self.say(f'  · exact ({hyp} (by linear_combination h0)).elim')
        self.say(f'subst {var}')
        self._set(var, v)


def cur(tab, expr):
    """`expr` (in the names of the general table) evaluated on the current fields of `tab`."""
    S = tab.m.SYM
    return sp.expand(expr.xreplace({S[n]: tab.m.sympify(x) for n, x in zip(names13, tab.f)}))


S_ = MG.SYM
a1, b1, c1, a2, b2, c2, a3, b3, c3 = [S_[n] for n in names13[:9]]
TAU = {2: b1 + c2, 3: -a1 + c3, 4: -a2 - b3}


def lc(var, val, hn):
    r = sp.cancel((S_[var] - sp.sympify(val)) / TAU[int(hn[1])])
    assert r.is_number, (var, val, hn)
    return f'({lean_expr(r)}) * {hn}'


def finishB(pf, phi):
    """The current table is `TB φ` for φ = (p2, p3, p4) (sympy, in current names)."""
    vals = toP_B(phi)
    for n, x, v in zip(names13, pf.tab.f, vals):
        assert sp.expand(pf.tab.m.sympify(x) - v) == 0, ('finishB', n, x, v)
    pf.say(f'exact Or.inr ⟨⟨{", ".join(lean_val(x) for x in phi)}⟩, by simp only [PB.toP]; congr 1 <;> ring⟩')


def finishM(pf, m):
    vals = toP_M(m)
    for n, x, v in zip(names13, pf.tab.f, vals):
        assert sp.expand(pf.tab.m.sympify(x) - v) == 0, ('finishM', n, x, v)
    pf.say(f'exact Or.inl ⟨⟨{", ".join(lean_val(x) for x in m)}⟩, by simp only [PM.toP]; congr 1 <;> ring⟩')


gen = Tab(MG, names13)


def branchB(tab, k, hyp, pre):
    """τ_k ≠ 0 (by `hyp`), after the substitutions `pre` (list of (var, val, lean proof))."""
    pf = P(BK, tab)
    for var, val, prf in pre:
        pf.say(f'have e_{var} : {var} = {lean_val(sp.sympify(val))} := by linear_combination {lc(var, val, prf)}')
        pf.say(f'subst {var}')
        pf._set(var, sp.sympify(val))
    t = cur(pf.tab, TAU[k])
    for var in ['c1', 'b2', 'a3']:
        pf.eqf(var, 0, t, hyp)
        t = cur(pf.tab, TAU[k])
    # the product: b1 = c2, a1 = -c3, a2 = b3 (where not already fixed)
    for rel in [b1 - c2, a1 + c3, a2 - b3]:
        r = cur(pf.tab, rel)
        if r == 0:
            continue
        cand = [v for v in pf.tab.free() if sp.Poly(r, S_[v]).degree() == 1 and
                sp.Poly(r, S_[v]).coeffs()[0].is_number]
        var = cand[0]
        vv = sp.solve(r, S_[var])[0]
        pf.eqf(var, vv, t, hyp)
        t = cur(pf.tab, TAU[k])
    # f = φ ⊗ φ
    phi = [cur(pf.tab, b1), cur(pf.tab, c3), cur(pf.tab, -a2)]
    ff = toP_B(phi)
    for n, v in zip(names13[9:], ff[9:]):
        if sp.expand(pf.tab.m.sympify(pf.tab.f[names13.index(n)]) - v) != 0:
            pf.eqv(n, v)
    finishB(pf, phi)
    return pf.lines


def branchA(tab):
    pf = P(BK, tab)
    for var, val, prf in [('b1', -c2, 'h2'), ('c3', a1, 'h3'), ('b3', -a2, 'h4')]:
        pf.say(f'have e_{var} : {var} = {lean_val(val)} := by linear_combination {lc(var, val, prf)}')
        pf.say(f'subst {var}')
        pf._set(var, val)
    m = [a3, -a2, a1, -b2, -c2, c1]
    ff = toP_M(m)
    for n, v in zip(names13[9:], ff[9:]):
        pf.eqv(n, v)
    finishM(pf, m)
    return pf.lines


def ind(lines, k):
    return [' ' * k + l[2:] if l.startswith('  ') else ' ' * k + l for l in lines]


LA = branchA(gen)
L2 = branchB(gen, 2, 'h2', [('c3', a1, 'h3'), ('b3', -a2, 'h4')])
L3 = branchB(gen, 3, 'h3', [('b3', -a2, 'h4')])
L4 = branchB(gen, 4, 'h4', [])
FROM = ['theorem fromID ' + gen.binders(),
        '    ' + gen.hyp() + ' :',
        '    IsAB (⟨' + ', '.join(names13) + '⟩ : P13 K) := by',
        '  by_cases h4 : -a2 - b3 = 0',
        '  · by_cases h3 : -a1 + c3 = 0',
        '    · by_cases h2 : b1 + c2 = 0']
FROM += ['      · ' + l.strip() if i == 0 else '        ' + l[2:] for i, l in enumerate(LA)]
FROM += ['      · ' + l.strip() if i == 0 else '        ' + l[2:] for i, l in enumerate(L2)]
FROM += ['    · ' + l.strip() if i == 0 else '      ' + l[2:] for i, l in enumerate(L3)]
FROM += ['  · ' + l.strip() if i == 0 else '    ' + l[2:] for i, l in enumerate(L4)]
FROM_TXT = '\n'.join(FROM)
print('part 1 done, facts', BK.n)

# =============================================================================================
# Part 2: normal forms (no identities needed)
# =============================================================================================
SM = MM.SYM
m11, m12, m13, m22, m23, m33 = [SM[n] for n in namesM]
u1, u2, u3, s = [SM[n] for n in EXTRA]


def famM(d):
    return Tab(MM, namesM).subst_many({k: str(v) for k, v in d.items()})


def mimage(src, fam, C):
    return image(src, fam, rows(C))


OUT = []


def thm(name, tab, lines, hyps='', doc=None):
    if doc:
        OUT.append(f'/-- {doc} -/')
    OUT.append(f'theorem {name} {tab.binders()} {hyps} :')
    OUT.append(f'    Cl13 ({tab.lean()}) := by')
    OUT.extend(lines)
    OUT.append('')


def via_lines(isoname, args, then):
    phi = f'({isoname} {args})' if args else isoname
    return f'exact Cl13.of_iso {phi} {then}'


def final(name, src, spec, C, hyps='', **kw):
    BK.iso(name, src, None, rows(C), hyps=hyps, final=spec_final(spec), **kw)


# --- diagonal family -----------------------------------------------------------------------------
D = famM({'m12': 0, 'm13': 0, 'm23': 0})
d1, d2, d3 = m11, m22, m33
perm = {  # congruence by a permutation matrix P: M ↦ det(P) P M Pᵀ
    (0, 1, 2): sp.eye(3),
    (1, 0, 2): sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 1]]),
    (2, 1, 0): sp.Matrix([[0, 0, 1], [0, 1, 0], [1, 0, 0]]),
    (0, 2, 1): sp.Matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]]),
}
ds = [d1, d2, d3]
nm = ['m11', 'm22', 'm33']
lines = []
# zero pattern → (spec, congruence) ; nz = nonzero positions
cases = []
# rank 0
t0 = D.subst_many({'m11': 0, 'm22': 0, 'm33': 0})
final('cD_S01', t0, 'S01', sp.eye(3))
# rank 1 at position i: move to 1 (P), then scale
for i in range(3):
    P_ = {0: perm[(0, 1, 2)], 1: perm[(1, 0, 2)], 2: perm[(2, 1, 0)]}[i]
    src = D.subst_many({nm[j]: 0 for j in range(3) if j != i})
    di = ds[i]
    sgn = P_.det()
    # after P: M = sgn·di·E11; scaling diag(λ,1,1): M11 = sgn·di·λ²/λ = sgn·di·λ → λ = 1/(sgn·di)
    C = sp.diag(1 / (sgn * di), 1, 1) * P_
    final(f'cD_S02_{i}', src, 'S02', C, hyps=f'(hd : {nm[i]} ≠ 0)')
# rank 2 with zero at position k: move zero to 3, nonzero a, b at 1, 2; d_a = -d_b s²
for k in range(3):
    P_ = {2: perm[(0, 1, 2)], 1: perm[(0, 2, 1)], 0: perm[(2, 1, 0)]}[k]
    nz = [j for j in range(3) if j != k]
    sgn = P_.det()
    src = D.subst_many({nm[k]: 0, nm[nz[0]]: f'-{nm[nz[1]]} * s^2' if True else ''})
    # after P (det sgn): diag(sgn·a, sgn·b, 0) at positions given by P
    Mp = sp.simplify(sgn * P_ * sp.diag(*[src.m.sympify(x) for x in [src.f[0], src.f[3], src.f[5]]]) * P_.T)
    A_, B_ = Mp[0, 0], Mp[1, 1]
    # C2 = [[1, t], [1, -t]] with t² = -A/B, then the third row ν
    tt = sp.symbols('tt')
    tsol = [x for x in sp.solve(sp.expand(B_ * tt ** 2 + A_), tt)]
    tv = [x for x in tsol if not any(isinstance(a, sp.Pow) and a.exp == sp.Rational(1, 2) for a in sp.preorder_traversal(x))]
    assert tv, ('rank2 t', A_, B_, tsol)
    tv = tv[0]
    nu = sp.symbols('nu')
    C = sp.Matrix([[1, tv, 0], [1, -tv, 0], [0, 0, nu]]) * P_
    Mn = sp.simplify(C * Mp.subs({}) * C.T / C.det()) if False else None
    C2 = C * P_.T
    Mf = sp.simplify(C2 * Mp * C2.T / C2.det())
    nusol = sp.solve(sp.Eq(Mf[0, 1], 1), nu)
    C = C.subs(nu, nusol[0])
    final(f'cD_S03_{k}', src, 'S03', C, hyps=f'(hs : s ≠ 0) (hd : {nm[nz[1]]} ≠ 0)')
# rank 3: d_i = u_i²; λ_i = u1u2u3/u_i
src3 = D.subst_many({'m11': 'u1^2', 'm22': 'u2^2', 'm33': 'u3^2'})
U = u1 * u2 * u3
final('cD_S05', src3, 'S05', sp.diag(U / u1, U / u2, U / u3), hyps='(h1 : u1 ≠ 0) (h2 : u2 ≠ 0) (h3 : u3 ≠ 0)')


def sq(var, name, hn):
    """Lines: obtain a square root `name` of `var` (≠ 0 by hn), substitute `var = name^2`."""
    return [f'obtain ⟨{name}, h{name}⟩ := IsAlgClosed.exists_eq_mul_self {var}',
            f'have hn{name} : {name} ≠ 0 := by rintro rfl; apply {hn}; linear_combination h{name}',
            f'have e{name} : {var} = {name}^2 := by linear_combination h{name}',
            f'subst e{name}']


L = ['  by_cases h1 : m11 = 0 <;> by_cases h2 : m22 = 0 <;> by_cases h3 : m33 = 0',
     '  · subst h1; subst h2; subst h3; exact Cl13.spec (by simp [L13]) cD_S01']
# order of cases: (=,=,≠) (=,≠,=) (=,≠,≠) (≠,=,=) (≠,=,≠) (≠,≠,=) (≠,≠,≠)
def r1(i, h0):
    zs = [f'subst {h}' for j, h in enumerate(['h1', 'h2', 'h3']) if j != i]
    return '  · ' + '; '.join(zs) + f'; exact Cl13.spec (by simp [L13]) (cD_S02_{i} {h0})'


def r2(k):
    nz = [j for j in range(3) if j != k]
    a, b = nm[nz[0]], nm[nz[1]]
    ha, hb = ['h1', 'h2', 'h3'][nz[0]], ['h1', 'h2', 'h3'][nz[1]]
    hk = ['h1', 'h2', 'h3'][k]
    return ['  · subst ' + hk,
            f'    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (-{a} / {b})',
            f'    have es : {a} = -{b} * s^2 := by field_simp at hs; linear_combination -hs' ,
            f'    have hs0 : s ≠ 0 := by rintro rfl; apply {ha}; simpa using es',
            f'    subst es',
            f'    exact Cl13.spec (by simp [L13]) (cD_S03_{k} hs0 {hb})']


L.append(r1(2, 'h3'))
L.append(r1(1, 'h2'))
L += r2(0)
L.append(r1(0, 'h1'))
L += r2(1)
L += r2(2)
L += ['  · ' + sq('m11', 'u1', 'h1')[0]] + ['    ' + x for x in sq('m11', 'u1', 'h1')[1:]]
L += ['    ' + x for x in sq('m22', 'u2', 'h2')]
L += ['    ' + x for x in sq('m33', 'u3', 'h3')]
L += ['    exact Cl13.spec (by simp [L13]) (cD_S05 hnu1 hnu2 hnu3)']
thm('clsD', D, L, doc='Diagonal `M`: the algebras `S₀₁`, `S₀₂`, `S₀₃`, `S₀₅`.')

# --- M₁: m12 = m13 = 0 ---------------------------------------------------------------------------
M1 = famM({'m12': 0, 'm13': 0})
src = M1
C = sp.Matrix([[1, 0, 0], [0, 1, 0], [0, -m23 / m22, 1]])
tg = mimage(src, D, C)
BK.iso('cM1_sh', src, tg, rows(C), hyps='(h : m22 ≠ 0)')
thm('clsM1_ne', M1, ['  ' + via_lines('cM1_sh', 'h', '(clsD)')], hyps='(h : m22 ≠ 0)')
# m22 = 0, m33 ≠ 0: swap 2 ↔ 3
s1 = M1.subst('m22', '0')
C = perm[(0, 2, 1)]
tg = mimage(s1, M1, C)
BK.iso('cM1_sw', s1, tg, rows(C))
new22 = tg.m.sympify(tg.f[3])
# m22 = m33 = 0, m23 ≠ 0: e3 + e4
s2 = M1.subst_many({'m22': '0', 'm33': '0'})
C = sp.Matrix([[1, 0, 0], [0, 1, 1], [0, 0, 1]])
tg2 = mimage(s2, M1, C)
BK.iso('cM1_ad', s2, tg2, rows(C))
new22b = tg2.m.sympify(tg2.f[3])
L = ['  by_cases h2 : m22 = 0',
     '  · subst h2',
     '    by_cases h3 : m33 = 0',
     '    · subst h3',
     '      by_cases h23 : m23 = 0',
     '      · subst h23; exact clsD',
     '      · ' + via_lines('cM1_ad', '', f'(clsM1_ne {ne_proof("h23", m23, new22b)})'),
     '    · ' + via_lines('cM1_sw', '', f'(clsM1_ne {ne_proof("h3", m33, new22)})'),
     '  · exact clsM1_ne h2']
thm('clsM1', M1, L, doc='`m₁₂ = m₁₃ = 0`.')

# --- general M -------------------------------------------------------------------------------------
MG6 = famM({})
C = sp.Matrix([[1, 0, 0], [-m12 / m11, 1, 0], [-m13 / m11, 0, 1]])
tg = mimage(MG6, M1, C)
BK.iso('cM_sh', MG6, tg, rows(C), hyps='(h : m11 ≠ 0)')
thm('clsM_ne', MG6, ['  ' + via_lines('cM_sh', 'h', '(clsM1)')], hyps='(h : m11 ≠ 0)')
sw = []
for nmz, cond, C, hv, old in [
        ('cM_sw2', {'m11': 0}, perm[(1, 0, 2)], 'h2', m22),
        ('cM_sw3', {'m11': 0, 'm22': 0}, perm[(2, 1, 0)], 'h3', m33),
        ('cM_ad2', {'m11': 0, 'm22': 0, 'm33': 0}, sp.Matrix([[1, 1, 0], [0, 1, 0], [0, 0, 1]]), 'h12', m12),
        ('cM_ad3', {'m11': 0, 'm22': 0, 'm33': 0, 'm12': 0}, sp.Matrix([[1, 0, 1], [0, 1, 0], [0, 0, 1]]), 'h13', m13)]:
    srcx = famM(cond)
    tgx = mimage(srcx, MG6, C)
    BK.iso(nmz, srcx, tgx, rows(C))
    sw.append((nmz, ne_proof(hv, old, tgx.m.sympify(tgx.f[0]))))
L = ['  by_cases h1 : m11 = 0',
     '  · subst h1',
     '    by_cases h2 : m22 = 0',
     '    · subst h2',
     '      by_cases h3 : m33 = 0',
     '      · subst h3',
     '        by_cases h12 : m12 = 0',
     '        · subst h12',
     '          by_cases h13 : m13 = 0',
     '          · subst h13; exact clsM1',
     f'          · {via_lines(sw[3][0], "", f"(clsM_ne {sw[3][1]})")}',
     f'        · {via_lines(sw[2][0], "", f"(clsM_ne {sw[2][1]})")}',
     f'      · {via_lines(sw[1][0], "", f"(clsM_ne {sw[1][1]})")}',
     f'    · {via_lines(sw[0][0], "", f"(clsM_ne {sw[0][1]})")}',
     '  · exact clsM_ne h1']
thm('clsM', MG6, L, doc='Case (A): `M` symmetric, `f = -adj M` (a unimodular Lie algebra with `f = κ/2`).')

# --- case (B) ------------------------------------------------------------------------------------------
SB = MB.SYM
p2, p3, p4 = [SB[n] for n in namesB]
TBf = Tab(MB, namesB)
BK.iso('cB_S01', TBf.subst_many({'p2': 0, 'p3': 0, 'p4': 0}), None, rows(sp.eye(3)),
       final=spec_final('S01'))
Cb = [[1, 0, -p2 / p4], [0, 1, -p3 / p4], [0, 0, 1 / p4]]   # rows of the new basis (in 𝒮)
Rb = sp.eye(4)
for i in range(3):
    for j in range(3):
        Rb[i + 1, j + 1] = Cb[i][j]
BK.iso('cB_S04', TBf, None, [list(Rb.row(i)) for i in range(4)], hyps='(h : p4 ≠ 0)',
       final=spec_final('S04'))
OB = []
for nmz, cond, C, hv, old in [
        ('cB_sw3', {'p4': 0}, perm[(0, 2, 1)], 'h3', p3),
        ('cB_sw2', {'p4': 0, 'p3': 0}, perm[(2, 1, 0)], 'h2', p2)]:
    srcx = TBf.subst_many(cond)
    tgx = image(srcx, TBf, rows(C))
    BK.iso(nmz, srcx, tgx, rows(C))
    OB.append((nmz, ne_proof(hv, old, tgx.m.sympify(tgx.f[2]))))
L = ['  by_cases h4 : p4 = 0',
     '  · subst h4',
     '    by_cases h3 : p3 = 0',
     '    · subst h3',
     '      by_cases h2 : p2 = 0',
     '      · subst h2; exact Cl13.spec (by simp [L13]) cB_S01',
     f'      · exact Cl13.of_iso {OB[1][0]} (Cl13.spec (by simp [L13]) (cB_S04 {OB[1][1]}))',
     f'    · exact Cl13.of_iso {OB[0][0]} (Cl13.spec (by simp [L13]) (cB_S04 {OB[0][1]}))',
     '  · exact Cl13.spec (by simp [L13]) (cB_S04 h4)']
thm('clsB', TBf, L, doc='Case (B): the algebras `S₀₁` (`φ = 0`) and `S₀₄`.')

# =============================================================================================
# Shape of an adapted table of type (1,3)
# =============================================================================================
POS = {'a1': (1, 2, 1), 'b1': (1, 2, 2), 'c1': (1, 2, 3), 'a2': (1, 3, 1), 'b2': (1, 3, 2),
       'c2': (1, 3, 3), 'a3': (2, 3, 1), 'b3': (2, 3, 2), 'c3': (2, 3, 3), 'f22': (1, 1, 0),
       'f23': (1, 2, 0), 'f24': (1, 3, 0), 'f33': (2, 2, 0), 'f34': (2, 3, 0), 'f44': (3, 3, 0)}
csym = {n: sp.Symbol('c%d%d%d' % POS[n]) for n in POS}
c0 = prod13([csym[n] for n in names13])
sl = []
for i in N4:
    for j in N4:
        for k in N4:
            val = c0[i][j][k]
            if i == 0:
                sl.append(f'  · exact (hl {j} {k}).trans (by simp [T13p, T13, prod13, P13.p, P13.q])')
                continue
            if j == 0:
                sl.append(f'  · exact (hr {i} {k}).trans (by simp [T13p, T13, prod13, P13.p, P13.q])')
                continue
            if val == sp.Symbol(f'c{i}{j}{k}'):
                sl.append('  · simp [T13p, T13, prod13, P13.p, P13.q]')
                continue
            vl = re.sub(r'c(\d)(\d)(\d)', r'c \1 \2 \3', sp.sstr(val))
            sk, si, sj = S13[k], S13[i], S13[j]
            sl.append(f'  · have p := parity hinv {j} {i} {k}')
            sl.append('    simp only [hs0, hs1, hs2, hs3] at p')
            sl.append(f'    have e : c {i} {j} {k} = {vl} := by linear_combination ({lean_expr(-si * sj if i != j else q(-1, 2))}) * p')
            sl.append('    simpa [T13p, T13, prod13, P13.p, P13.q] using e')
SHAPE = '\n'.join(('    · ' + l[4:]) if l.startswith('  · ') else ('      ' + l[4:]) for l in sl)
FIELDS = ', '.join('c %d %d %d' % POS[n] for n in names13)

HDR = '''set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.show false
set_option linter.deprecated false
'''

L13 = ', '.join(f'Paper.S0{i}' for i in range(1, 6))
PRE = f'''import Structurable.Section2Complete
import Structurable.Section2Lem13
import Structurable.Section2RowsS
import Structurable.Section5Prop23

{HDR}
/-!
# Theorem 11 (`Th13`, type `(1,3)`) (generated by `scripts/gen_thm11.py`)

`T13 p q` is the algebra `(13mult)`: `e₁` the unit, `𝒮 = ⟨e₂, e₃, e₄⟩`,
`st = f(s,t)e₁ + s×t`.

* `thm11_iff` — **Theorem 11**: `T13 p q` is structurable iff (A) `(𝒮, ×)` is a unimodular Lie
  algebra and `f = κ/2`, or (B) `s×t = φ(s)t - φ(t)s`, `f = φ ⊗ φ` for a linear functional `φ`;
* `thm11_iff_S` — in particular `T13 p q` is then isomorphic to one of `S₀₁, …, S₀₅`;
* `thm11` — every `4`-dimensional unital structurable algebra of type `(1,3)` is isomorphic to
  one of `S₀₁, …, S₀₅`.

Deviations from the paper (same result): the case `τ ≠ 0` is treated with explicit polynomial
certificates (instead of a density argument), and the classification of `3`-dimensional
unimodular Lie algebras [IKV19] is proved here: `x × y = M(x ∧ y)` with `M` symmetric, and `M`
is brought to a normal form by changes of basis (`clsM`, `clsD`).
-/

namespace Structurable.Th13C

open Module TAlg

variable {{K : Type*}} [Field K] [CharZero K]

/-- The fifteen parameters of `(13mult)`. -/
structure P13 (K : Type*) where
  a1 : K
  b1 : K
  c1 : K
  a2 : K
  b2 : K
  c2 : K
  a3 : K
  b3 : K
  c3 : K
  f22 : K
  f23 : K
  f24 : K
  f33 : K
  f34 : K
  f44 : K

def P13.p (P : P13 K) : Cross3 K := ⟨P.a1, P.b1, P.c1, P.a2, P.b2, P.c2, P.a3, P.b3, P.c3⟩
def P13.q (P : P13 K) : Sym3 K := ⟨P.f22, P.f23, P.f24, P.f33, P.f34, P.f44⟩

def T13p (P : P13 K) : Table K 4 := T13 P.p P.q

/-- Case (A): `x × y = M(x ∧ y)`, `M` symmetric, and `f = -adj M`. -/
structure PM (K : Type*) where
  m11 : K
  m12 : K
  m13 : K
  m22 : K
  m23 : K
  m33 : K

def PM.toP (M : PM K) : P13 K :=
  ⟨M.m13, M.m23, M.m33, -M.m12, -M.m22, -M.m23, M.m11, M.m12, M.m13,
    -(M.m22 * M.m33 - M.m23 ^ 2), M.m12 * M.m33 - M.m13 * M.m23, M.m13 * M.m22 - M.m12 * M.m23,
    -(M.m11 * M.m33 - M.m13 ^ 2), M.m11 * M.m23 - M.m12 * M.m13, -(M.m11 * M.m22 - M.m12 ^ 2)⟩

def TM (M : PM K) : Table K 4 := T13p M.toP

/-- Case (B): `φ = (p2, p3, p4)`. -/
structure PB (K : Type*) where
  p2 : K
  p3 : K
  p4 : K

def PB.toP (φ : PB K) : P13 K :=
  ⟨-φ.p3, φ.p2, 0, -φ.p4, 0, φ.p2, 0, -φ.p4, φ.p3,
    φ.p2 ^ 2, φ.p2 * φ.p3, φ.p2 * φ.p4, φ.p3 ^ 2, φ.p3 * φ.p4, φ.p4 ^ 2⟩

def TB (φ : PB K) : Table K 4 := T13p φ.toP

/-- The outcome of the identities: case (A) or case (B). -/
def IsAB (P : P13 K) : Prop := (∃ M : PM K, P = M.toP) ∨ ∃ φ : PB K, P = φ.toP

/-- A row of Theorem 7 as an explicit table. -/
lemma tab_eq (S : Spec) (T : Fin 4 → Fin 4 → Fin 4 → ℚ) (hT : ∀ i j k, S.table.c i j k = T i j k) :
    S.tableK K = ⟨fun i j k => ((T i j k : ℚ) : K), fun i => if (i : ℕ) < S.h then 1 else -1⟩ := by
  unfold Spec.tableK Table.map
  congr 1
  · funext i j k
    rw [hT]
    rfl
  · funext i
    simp only [Spec.table, Spec.sZ]
    split_ifs <;> simp

/-- The algebras `S₀₁, …, S₀₅`. -/
def L13 : List Spec := [{L13}]

def Cl13 (t : Table K 4) : Prop := ∃ S ∈ L13, Nonempty (IsoInv (sig t) (sig (S.tableK K)))

theorem Cl13.of_iso {{t t' : Table K 4}} (φ : IsoInv (sig t) (sig t')) (h : Cl13 t') : Cl13 t := by
  obtain ⟨S, hS, ⟨ψ⟩⟩ := h
  exact ⟨S, hS, ⟨φ.trans ψ⟩⟩

theorem Cl13.spec {{t : Table K 4}} {{S : Spec}} (hS : S ∈ L13)
    (h : Nonempty (IsoInv (sig t) (sig (S.tableK K)))) : Cl13 t := ⟨S, hS, h⟩

'''

MID = f'''
/-! ## The values of `ID` and the alternative (A)/(B) -/
'''

POST = f'''
/-! ## The conditions (A) and (B) of Theorem 11 -/

/-- The Killing form `κ(x,y) = tr(ad_x ad_y)` of `(𝒮, ×)`. -/
def kappa (p : Cross3 K) (x y : Fin 3 → K) : K := ∑ j, cross p x (cross p y (Pi.single j 1)) j

/-- `φ(x)` for the functional with coordinates `φ`. -/
def ev (φ x : Fin 3 → K) : K := ∑ i, φ i * x i

/-- (A): `(𝒮, ×)` is a unimodular Lie algebra and `f = κ/2`. -/
def CondA (p : Cross3 K) (q : Sym3 K) : Prop :=
  (∀ x y z, cross p (cross p x y) z + cross p (cross p y z) x + cross p (cross p z x) y = 0) ∧
  (∀ x, tau p x = 0) ∧ ∀ x y, fB q x y = kappa p x y / 2

/-- (B): `s × t = φ(s)t - φ(t)s` and `f(s,t) = φ(s)φ(t)` for a linear functional `φ`. -/
def CondB (p : Cross3 K) (q : Sym3 K) : Prop :=
  ∃ φ : Fin 3 → K, ∀ s t, cross p s t = ev φ s • t - ev φ t • s ∧ fB q s t = ev φ s * ev φ t

theorem condA_M (M : PM K) : CondA M.toP.p M.toP.q := by
  refine ⟨fun x y z => ?_, fun x => ?_, fun x y => ?_⟩
  · funext k
    fin_cases k <;> simp [cross, PM.toP, P13.p, Fin.sum_univ_three] <;> ring
  · simp [tau, cross, PM.toP, P13.p, Fin.sum_univ_three, Pi.single_apply] <;> ring
  · simp [fB, gram, kappa, cross, PM.toP, P13.p, P13.q, Fin.sum_univ_three, Pi.single_apply]
    ring

theorem condB_B (φ : PB K) : CondB φ.toP.p φ.toP.q := by
  refine ⟨![φ.p2, φ.p3, φ.p4], fun s t => ⟨?_, ?_⟩⟩
  · funext k
    fin_cases k <;> simp [cross, ev, PB.toP, P13.p, Fin.sum_univ_three] <;> ring
  · simp [fB, gram, ev, PB.toP, P13.q, Fin.sum_univ_three]
    ring

theorem M_of_condA (P : P13 K) (h : CondA P.p P.q) : ∃ M : PM K, P = M.toP := by
  obtain ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3, f22, f23, f24, f33, f34, f44⟩ := P
  obtain ⟨-, ht, hf⟩ := h
{{MA}}

theorem B_of_condB (P : P13 K) (h : CondB P.p P.q) : ∃ φ : PB K, P = φ.toP := by
  obtain ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3, f22, f23, f24, f33, f34, f44⟩ := P
  obtain ⟨φ, hφ⟩ := h
{{MB}}

theorem T13_eq (p : Cross3 K) (q : Sym3 K) :
    T13 p q = T13p ⟨p.a1, p.b1, p.c1, p.a2, p.b2, p.c2, p.a3, p.b3, p.c3,
      q.f22, q.f23, q.f24, q.f33, q.f34, q.f44⟩ := rfl

theorem rows13 : ∀ S ∈ (L13 : List Spec), ∀ x y z w : TAlg (S.tableK K),
    ID (sig (S.tableK K)) x y z w = 0 := by
  intro S hS
  simp only [L13, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl
  · exact (isStructurable_iff_ID (Paper.S01_row K).1).1 (Paper.S01_row K).2.2.2
  · exact (isStructurable_iff_ID (Paper.S02_row K).1).1 (Paper.S02_row K).2.2.2
  · exact (isStructurable_iff_ID (Paper.S03_row K).1).1 (Paper.S03_row K).2.2.2
  · exact (isStructurable_iff_ID (Paper.S04_row K).1).1 (Paper.S04_row K).2.2.2
  · exact (isStructurable_iff_ID (Paper.S05_row K).1).1 (Paper.S05_row K).2.2.2

theorem ID_of_Cl13 {{t : Table K 4}} (h : Cl13 t) : ∀ x y z w : TAlg t, ID (sig t) x y z w = 0 := by
  obtain ⟨S, hS, ⟨ψ⟩⟩ := h
  exact ψ.symm.ID_zero (rows13 S hS)

theorem cl_of_AB {{P : P13 K}} (h : IsAB P) : Cl13 (T13p P) := by
  rcases h with ⟨M, rfl⟩ | ⟨φ, rfl⟩
  · obtain ⟨m11, m12, m13, m22, m23, m33⟩ := M
    exact clsM
  · obtain ⟨p2, p3, p4⟩ := φ
    exact clsB

/-- **Theorem 11.** The algebra `(13mult)` is structurable iff (A) or (B) holds. -/
theorem thm11_iff (p : Cross3 K) (q : Sym3 K) :
    (∀ x y z w : TAlg (T13 p q), ID (sig (T13 p q)) x y z w = 0) ↔ CondA p q ∨ CondB p q := by
  rw [T13_eq]
  constructor
  · intro h
    rcases fromID h with ⟨M, hM⟩ | ⟨φ, hφ⟩
    · left
      have := condA_M M
      rw [← hM] at this
      exact this
    · right
      have := condB_B φ
      rw [← hφ] at this
      exact this
  · intro h
    apply ID_of_Cl13
    apply cl_of_AB
    rcases h with h | h
    · exact Or.inl (M_of_condA _ h)
    · exact Or.inr (B_of_condB _ h)

/-- **Theorem 11, "in particular".** If `(13mult)` is structurable, it is isomorphic to one of
`S₀₁, …, S₀₅`. -/
theorem thm11_iff_S (p : Cross3 K) (q : Sym3 K)
    (h : ∀ x y z w : TAlg (T13 p q), ID (sig (T13 p q)) x y z w = 0) :
    ∃ S ∈ L13, Nonempty (IsoInv (sig (T13 p q)) (sig (S.tableK K))) := by
  rw [T13_eq] at h ⊢
  exact cl_of_AB (fromID h)

/-! ## The shape of an adapted table of type `(1,3)` -/

omit [IsAlgClosed K] in
theorem parity {{n : ℕ}} {{t : Table K n}} (hinv : IsInvolution (sig t)) (i j k : Fin n) :
    t.s k * t.c i j k = t.s i * t.s j * t.c j i k := by
  have := congrArg (fun x => coord x k) (hinv.antimul (e i) (e j))
  simp only [coord_sig, coord_mul, coord_mul', coord_e] at this
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
  linear_combination this

omit [IsAlgClosed K] in
theorem isInvolution_of_iso {{A B : Type*}} [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] {{σA : A →ₗ[K] A}} {{σB : B →ₗ[K] B}}
    (φ : IsoInv σA σB) (h : IsInvolution σA) : IsInvolution σB where
  invol y := by
    obtain ⟨x, rfl⟩ := φ.toLinearEquiv.surjective y
    rw [← φ.map_invol', ← φ.map_invol', h.invol]
  antimul y y' := by
    obtain ⟨x, rfl⟩ := φ.toLinearEquiv.surjective y
    obtain ⟨x', rfl⟩ := φ.toLinearEquiv.surjective y'
    rw [← φ.map_mul', ← φ.map_invol', h.antimul, φ.map_mul', φ.map_invol', φ.map_invol']

omit [IsAlgClosed K] in
theorem shape13 (c : Fin 4 → Fin 4 → Fin 4 → K) (s : Fin 4 → K)
    (hs0 : s 0 = 1) (hs1 : s 1 = -1) (hs2 : s 2 = -1) (hs3 : s 3 = -1)
    (hl : ∀ j k, c 0 j k = if j = k then 1 else 0) (hr : ∀ i k, c i 0 k = if i = k then 1 else 0)
    (hinv : IsInvolution (sig (⟨c, s⟩ : Table K 4))) :
    (⟨c, s⟩ : Table K 4) = T13p ⟨{FIELDS}⟩ := by
  unfold T13p T13
  congr 1
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k
{SHAPE}
  · funext i
    fin_cases i <;> simp [hs0, hs1, hs2, hs3]

theorem thm11_table (t : Table K 4) (hs : ∀ i, t.s i = if (i : ℕ) < 1 then 1 else -1)
    (hl : ∀ (i : Fin 4) j k, (i : ℕ) = 0 → t.c i j k = if j = k then 1 else 0)
    (hr : ∀ i (j : Fin 4) k, (j : ℕ) = 0 → t.c i j k = if i = k then 1 else 0)
    (hinv : IsInvolution (sig t)) (hID : ∀ x y z w : TAlg t, ID (sig t) x y z w = 0) :
    Cl13 t := by
  obtain ⟨c, s⟩ := t
  have ht := shape13 c s (by simpa using hs 0) (by simpa using hs 1) (by simpa using hs 2)
    (by simpa using hs 3) (fun j k => hl 0 j k rfl) (fun i k => hr i 0 k rfl) hinv
  rw [ht] at hID ⊢
  exact cl_of_AB (fromID hID)

end Structurable.Th13C

namespace Structurable

open Module TAlg Th13C

/-- **Theorem 11** (`Th13`, classification). Let `K` be an algebraically closed field of
characteristic `0` (the paper: `ℂ`). Every `4`-dimensional unital structurable algebra over `K`
of type `(1,3)` is isomorphic to one of `S₀₁, …, S₀₅`. -/
theorem thm11 {{K : Type*}} [Field K] [CharZero K] [IsAlgClosed K] {{A : Type*}} [NonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hA : finrank K A = 4) {{σ : A →ₗ[K] A}} (hS : IsStructurable σ) (htype : type σ = (1, 3)) :
    ∃ S ∈ L13, Nonempty (IsoInv σ (sig (S.tableK K))) := by
  have hh : finrank K (herm σ) = 1 := congrArg Prod.fst htype
  have h1 : (1 : A) ≠ 0 := by
    intro h10
    have : ∀ x : A, x = 0 := fun x => by rw [← mul_one x, h10, mul_zero]
    have : finrank K A = 0 := by
      rw [finrank_eq_zero_iff]
      intro x; exact ⟨1, one_ne_zero, by rw [this (1 • x)]⟩
    omega
  obtain ⟨t, hs, hl, hr, ⟨φ⟩⟩ := exists_iso_table hS.1 hA hh (by norm_num) h1
  have hID := φ.ID_zero ((isStructurable_iff_ID hS.1).1 hS)
  obtain ⟨S, hS', ⟨ψ⟩⟩ := thm11_table t hs hl hr (isInvolution_of_iso φ hS.1) hID
  exact ⟨S, hS', ⟨φ.trans ψ⟩⟩

end Structurable
'''

# --- M_of_condA / B_of_condB bodies --------------------------------------------------------------
X = sp.symbols('x0:3')
Y = sp.symbols('y0:3')


def cross_s(p, x, y):
    A1, B1, C1, A2, B2, C2, A3, B3, C3 = p
    w = [x[0] * y[1] - x[1] * y[0], x[0] * y[2] - x[2] * y[0], x[1] * y[2] - x[2] * y[1]]
    return [w[0] * v1 + w[1] * v2 + w[2] * v3 for v1, v2, v3 in zip([A1, B1, C1], [A2, B2, C2], [A3, B3, C3])]


pg = [a1, b1, c1, a2, b2, c2, a3, b3, c3]
E = lambda i: [1 if k == i else 0 for k in range(3)]
tauv = [sp.expand(sum(cross_s(pg, E(i), E(j))[j] for j in range(3))) for i in range(3)]
kap = [[sp.expand(sum(cross_s(pg, E(i), cross_s(pg, E(j), E(l)))[l] for l in range(3))) for j in range(3)]
       for i in range(3)]
fn = [['f22', 'f23', 'f24'], ['f23', 'f33', 'f34'], ['f24', 'f34', 'f44']]
MA = []
for i in range(3):
    MA.append(f'  have t{i} : {lean_val(tauv[i])} = 0 := by')
    MA.append(f'    have := ht (Pi.single {i} 1)')
    MA.append(f'    simp [tau, cross, P13.p, Fin.sum_univ_three, Pi.single_apply] at this')
    MA.append(f'    linear_combination this')
pairs = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
for (i, j) in pairs:
    MA.append(f'  have k{i}{j} : {fn[i][j]} = {lean_val(kap[i][j] / 2)} := by')
    MA.append(f'    have := hf (Pi.single {i} 1) (Pi.single {j} 1)')
    MA.append(f'    simp [fB, gram, kappa, cross, P13.p, P13.q, Fin.sum_univ_three, Pi.single_apply] at this')
    MA.append(f'    linear_combination this')
# substitutions from τ = 0: c2 = -b1 (t0), c3 = a1 (t1), b3 = -a2 (t2)
sub = {}
for var, val, tn in [('c2', -b1, 't0'), ('c3', a1, 't1'), ('b3', -a2, 't2')]:
    tv = tauv[int(tn[1])]
    r = sp.cancel((S_[var] - val) / tv)
    assert r.is_number, (var, tv)
    MA.append(f'  have e{var} : {var} = {lean_val(val)} := by linear_combination ({lean_expr(r)}) * {tn}')
    MA.append(f'  subst {var}')
    sub[S_[var]] = val
Mv = [a3, -a2, a1, -b2, b1, c1]
fv = toP_M(Mv)
MA.append(f'  refine ⟨⟨{", ".join(lean_val(x) for x in Mv)}⟩, ?_⟩')
MA.append('  simp only [PM.toP]')
parts = []
for n, v in zip(names13, fv):
    if n.startswith('f'):
        i, j = [p_ for p_ in pairs if fn[p_[0]][p_[1]] == n][0]
        kk = sp.expand(kap[i][j].subs(sub) / 2)
        assert sp.expand(kk - v) == 0, (n, kk, v)
        parts.append(f'by linear_combination k{i}{j}')
    else:
        parts.append('by ring')
MA.append('  congr 1 <;> first | ring1 | ' + ' | '.join(f'linear_combination k{i}{j}' for (i, j) in pairs))
# B
MBL = []
names_cross = ['a1', 'b1', 'c1', 'a2', 'b2', 'c2', 'a3', 'b3', 'c3']
hyps_b = []
for idx, (i, j) in enumerate([(0, 1), (0, 2), (1, 2)]):
    for k in range(3):
        rhs = []
        if j == k:
            rhs.append(f'φ {i}')
        if i == k:
            rhs.append(f'-φ {j}')
        r = ' + '.join(rhs) if rhs else '0'
        n = names_cross[3 * idx + k]
        MBL.append(f'  have x{i}{j}{k} : {n} = {r} := by')
        MBL.append(f'    have := congrFun (hφ (Pi.single {i} 1) (Pi.single {j} 1)).1 {k}')
        MBL.append(f'    simp [cross, ev, P13.p, Fin.sum_univ_three, Pi.single_apply] at this')
        MBL.append(f'    linear_combination this')
        hyps_b.append(f'x{i}{j}{k}')
for (i, j) in pairs:
    MBL.append(f'  have y{i}{j} : {fn[i][j]} = φ {i} * φ {j} := by')
    MBL.append(f'    have := (hφ (Pi.single {i} 1) (Pi.single {j} 1)).2')
    MBL.append(f'    simp [fB, gram, ev, P13.q, Fin.sum_univ_three, Pi.single_apply] at this')
    MBL.append(f'    linear_combination this')
    hyps_b.append(f'y{i}{j}')
MBL.append('  refine ⟨⟨φ 0, φ 1, φ 2⟩, ?_⟩')
MBL.append('  simp only [PB.toP]')
MBL.append('  congr 1 <;> first | ' + ' | '.join(f'linear_combination {h}' for h in hyps_b))
POST = POST.replace('{MA}', '\n'.join(MA)).replace('{MB}', '\n'.join(MBL))

out = PRE + '\n'.join(GI.out) + MID + '\n'.join(G.out) + '\n' + FROM_TXT + '\n\nvariable [IsAlgClosed K]\n\n' + '\n'.join(OUT) + POST
open(os.path.join(ROOT, 'Structurable', 'Section2Thm11.lean'), 'w', encoding='utf-8').write(out)
print('written; isos', sum(1 for l in GI.out if l.startswith(('noncomputable def', 'theorem'))), 'facts', BK.n)
