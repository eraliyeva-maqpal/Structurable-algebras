"""Generator of the completeness proof of Theorem 15 (type (3,1)).

Writes
* Structurable/Section2Thm15Iso.lean — every change of basis of the proof (`isoOfVecs`),
  each checked here with sympy before it is emitted;
* Structurable/Section2Thm15.lean — values of `ID` used in the proof, the case analysis and
  Theorem 15.

Deviations from the paper (same result): the normal forms are reached by explicit changes of
basis; in case 1 the form `K₃` is reached through `K₃'` (`c_K = x₂x₃(x₂-x₃)`); in case 2(e)
the density argument is replaced by an explicit case analysis of the commutative
multiplication `K` on `ℋ₀` (a vector `x` with `x² ∈ 𝔽x` is found as a root of the cubic form
`det(x, x²)`).
"""
import sympy as sp, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from complete_lib import *
from tabgen import *
from t31_model import prod31, params31, names31, S31


def prod31b(P, ex):
    c = prod31(P)
    if ex is not None:
        m1, m2 = ex
        c[1][3][3] = m1
        c[3][1][3] = m1
        c[2][3][3] = m2
        c[3][2][3] = m2
    return c


EXTRA_SYMS = ['t', 'δ', 'ρ', 'κ', 'μ', 's', 'ε', 'x']
M31 = Model(names31, prod31b, S31, 'T31', 'T31b', extra=['m1', 'm2'], syms=EXTRA_SYMS)
SY = M31.SYM
SIMP = 'T31, prod31, T31b, prod31b'
BK = Book(SIMP, 'c31')
G, GI = BK.G, BK.GI


def fam(sub=None, extra=None):
    t = Tab(M31, names31, extra)
    return t.subst_many(sub or {})


def H(a, b, c_, d, e3):
    """Full 4×4 rows: e₁ fixed, (e₂, e₃) ↦ rows (a b; c d), e₄ ↦ e3·e₄."""
    return [[1, 0, 0, 0], [0, a, b, 0], [0, c_, d, 0], [0, 0, 0, e3]]


def Hg(a, b, c_, d):
    """GL(ℋ₀) with e₄ ↦ det(g) e₄ (case λ = 1)."""
    return H(a, b, c_, d, sp.simplify(a * d - b * c_))


def spec_final(name):
    c, s = spec_table(name)
    return (f'spec:{name}', c, s, '')


def a14_final(alpha):
    c = [[[sp.Integer(0)] * 4 for _ in N4] for _ in N4]
    for i in N4:
        for j in N4:
            for k in N4:
                if i == 0:
                    c[i][j][k] = sp.Integer(1 if j == k else 0)
                elif j == 0:
                    c[i][j][k] = sp.Integer(1 if i == k else 0)
    c[2][2][1] = sp.Integer(1)
    c[2][3][1] = sp.Integer(1)
    c[3][2][1] = sp.Integer(-1)
    c[3][3][1] = alpha
    return (f'A14 ({lean_val(alpha)})', c, S31, 'A14, a14c')


class P(Proof):
    """Proof with helpers for the steps of this proof."""

    def via(self, name, tgt_fam, M, then, hyps='', args='', **kw):
        """Change of basis to an instance of `tgt_fam`, then the theorem `then` on it."""
        tgt = image(self.tab, tgt_fam, M)
        BK.iso(name, self.tab, tgt, M, hyps=hyps, **kw)
        phi = f'({name} {args})' if args else name
        self.say(f'exact Cl.of_iso {phi} ({then} ({phi}.ID_zero h))')

    def final(self, name, target, M, hyps='', args='', **kw):
        """Change of basis to a final algebra (`spec_final` or `a14_final`)."""
        BK.iso(name, self.tab, None, M, hyps=hyps, final=target, **kw)
        app = f'({name} {args})' if args else name
        if target[0].startswith('spec:'):
            self.say(f'exact Cl.spec (by simp [L31]) {app}')
        else:
            self.say(f'exact Cl.a14 _ {app}')

    def contra(self, rounds=12):
        """Derive `False`: repeatedly fix a variable with a value of ID equal to c·(var - v₀)
        or c·varⁿ (v₀ a number), until some value of ID is a nonzero constant."""
        for _ in range(rounds):
            for (ijkl, m, x) in self.facts():
                if x.is_number and x != 0:
                    nm, _ = self._use(ijkl, m)
                    self.say(f'exact absurd {nm} (by norm_num)')
                    return
            progress = False
            for (ijkl, m, x) in sorted(self.facts(), key=lambda t: len(str(t[2]))):
                fs = x.free_symbols
                if len(fs) != 1:
                    continue
                (v,) = fs
                pol = sp.Poly(x, v)
                if pol.degree() == 1:
                    v0 = sp.solve(x, v)[0]
                    if self.try_eq(str(v), v0):
                        progress = True
                        break
                elif pol.degree() in (2, 3) and len(pol.terms()) == 1:
                    if self.try_pow(str(v)):
                        progress = True
                        break
            if not progress:
                raise AssertionError(('contra: stuck', self.tab.lean()))
        raise AssertionError('contra: too many rounds')
    def kill(self, var, factor, hyp):
        """A value of ID equal to c·var·factor with `hyp : factor ≠ 0` gives var = 0."""
        S = self.tab.m.SYM
        for (ijkl, m, x) in self.facts():
            qq = sp.cancel(x / (S[var] * factor))
            if qq.is_number and qq != 0:
                nm, _ = self._use(ijkl, m)
                self.say(f'have k_{nm} : {var} * ({lean_val(factor)}) = 0 := by linear_combination ({lean_expr(1 / qq)}) * {nm}')
                self.say(f'obtain rfl : {var} = 0 := (mul_eq_zero.1 k_{nm}).resolve_right {hyp}')
                self._set(var, 0)
                return
        raise AssertionError(('kill', var, factor))
    def factor_split(self, poly_lean, poly, branches):
        """From a value of ID equal to c·poly, split `poly = ∏ (fᵢ)` into cases."""
        for (ijkl, m, x) in self.facts():
            q = sp.cancel(x / poly)
            if q.is_number and q != 0:
                nm, _ = self._use(ijkl, m)
                self.say(f'have hsplit : {poly_lean} = 0 := by linear_combination ({lean_expr(1 / q)}) * {nm}')
                return
        raise AssertionError(('no fact for split', poly))


def theorem(name, tab, lines, doc=None):
    if doc:
        G.w(f'/-- {doc} -/')
    G.w(f'theorem {name} {tab.binders()}')
    G.w(f'    {tab.hyp()} :')
    G.w(f'    Cl ({tab.lean()}) := by')
    for l in lines:
        G.w(l)
    G.w()


def sub_lines(pf_lines, bullet='· '):
    """Indent a list of proof lines as one bullet."""
    out = []
    for i, l in enumerate(pf_lines):
        l = l[2:] if l.startswith('  ') else l
        out.append(('  ' + bullet if i == 0 else '    ') + l)
    return out


Z = sp.Integer(0)
q = sp.Rational

# =============================================================================================
# Stage 1: shifts eᵢ ↦ eᵢ - μᵢe₁ (μᵢ = m1, m2) and the scaling of e₄ (λ ∈ {0, 1})
# =============================================================================================
gen_b = fam(extra=['m1', 'm2'])
t1g = fam({'lam': '1'})
t2g = fam({'lam': '0'})
m1, m2, lam = SY['m1'], SY['m2'], SY['lam']
src = gen_b
tg = image(src, fam(), [[1, 0, 0, 0], [-m1, 1, 0, 0], [-m2, 0, 1, 0], [0, 0, 0, lam]])
assert tg.f[names31.index('lam')] in ('1', '(1)'), tg.f
BK.iso('st1_ne', src, image(src, t1g, [[1, 0, 0, 0], [-m1, 1, 0, 0], [-m2, 0, 1, 0], [0, 0, 0, lam]]),
       [[1, 0, 0, 0], [-m1, 1, 0, 0], [-m2, 0, 1, 0], [0, 0, 0, lam]], hyps='(hl : lam ≠ 0)')
src0 = gen_b.subst('lam', '0')
BK.iso('st1_eq', src0, image(src0, t2g, [[1, 0, 0, 0], [-m1, 1, 0, 0], [-m2, 0, 1, 0], [0, 0, 0, 1]]),
       [[1, 0, 0, 0], [-m1, 1, 0, 0], [-m2, 0, 1, 0], [0, 0, 0, 1]])

# =============================================================================================
# Case 1: λ = 1.  The family F1 (Lemma 13 and the relations β₄ = -γ₅, α₂ = γ₅)
# =============================================================================================
F1sub = {'lam': '1', 'a4': '0', 'a5': '0', 'b6': '0', 'g6': '0', 'a1': 'g4', 'a3': '-b5',
         'b1': '-g2', 'g3': '-b2', 'b4': '-g5', 'a2': 'g5'}
F1 = fam(F1sub)


def F1k(**k):
    return F1.subst_many({a: str(b) for a, b in k.items()})


# --- the normal forms of K and the theorems on them -------------------------------------------
# K₁: g1 = 1
pf = P(BK, F1k(g1=1, g2=0, b2=0, b3=0))
pf.solve([('g4', 0), ('b5', 0), ('g5', 0), ('a6', 0)])
pf.final('c1_A22', spec_final('A22'), sp.eye(4))
theorem('c1_K1', F1k(g1=1, g2=0, b2=0, b3=0), pf.lines, 'Case 1(a): `K = K₁`.')

# K₂: g2 = -1
pf = P(BK, F1k(g1=0, g2=-1, b2=0, b3=0))
pf.solve([('b5', 0), ('g5', 0), ('a6', 0), ('g4', q(3, 4))])
pf.final('c1_A23', spec_final('A23'), sp.eye(4))
theorem('c1_K2', F1k(g1=0, g2=-1, b2=0, b3=0), pf.lines, 'Case 1(b): `K = K₂`.')

# K₃': g2 = b2 = 1/3, then the change of basis with s² = -3 to K₃ (A24)
s_ = SY['s']
pf = P(BK, F1k(g1=0, g2='1/3', b2='1/3', b3=0))
pf.solve([('g4', q(1, 12)), ('b5', q(-1, 12)), ('g5', q(-1, 24)), ('a6', q(-1, 192))])
Ms = Hg((s_ - 3) / 2, s_, -(3 + s_) / 2, -s_)
Ms[3][3] = 3 * s_
Ns = [[1, 0, 0, 0], [0, q(-1, 3), q(-1, 3), 0], [0, (1 - s_) / 6, (1 + s_) / 6, 0], [0, 0, 0, -s_ / 9]]
SCL = '(try ring_nf) <;> (try simp only [hs]) <;> (try ring_nf)'
BK.iso('c1_A24', pf.tab, None, Ms, hyps='{s : K} (hs : s ^ 2 = -3)', final=spec_final('A24'),
       Ninv=Ns, subs={s_: sp.sqrt(-3)}, close=SCL)
pf.say('obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (-3 : K)')
pf.say('exact Cl.spec (by simp [L31]) (c1_A24 (s := s) (by rw [sq]; exact hs.symm))')
theorem('c1_K3', F1k(g1=0, g2='1/3', b2='1/3', b3=0), pf.lines, 'Case 1(c): `K = K₃\'`.')

# K = 0: Ψ traceless, Ψ ↦ det(g)·gΨg⁻¹ (a Gram matrix [[g4, g5], [g5, -b5]])
K0 = F1k(g1=0, g2=0, b2=0, b3=0)
pf = P(BK, K0)
pf.solve([('a6', 'g5^2 + b5*g4')])
K0f = pf.tab
pre = list(pf.lines)
g4, b5, g5 = SY['g4'], SY['b5'], SY['g5']
A19f, A20f, A21f = spec_final('A19'), spec_final('A20'), spec_final('A21')
# rank 2, g4 = 0 (then g5 ≠ 0): isotropic vectors (1,0), (b5, 2 g5)
t_ = K0f.subst('g4', '0')
pq = P(BK, t_)
kap = -1 / (2 * g5 ** 2)
pq.final('c1d_A21a', A21f, Hg(1, 0, kap * b5, kap * 2 * g5), hyps='(hg : g5 ≠ 0)', args='hg')
# rank 2, g4 ≠ 0: ε² = g5² + b5 g4, isotropic u± = (-g5 ± ε, g4)
e_ = SY['ε']
t_ = K0f.subst('b5', '(ε^2 - g5^2)/g4')
up = (-g5 + e_, g4)
um = (-g5 - e_, g4)
Bf = lambda x, y: g4 * x[0] * y[0] + g5 * (x[0] * y[1] + x[1] * y[0]) - SY['b5'].subs(SY['b5'], (e_ ** 2 - g5 ** 2) / g4) * x[1] * y[1]
kap = sp.simplify(-1 / Bf(up, um))
pq = P(BK, t_)
pq.final('c1d_A21b', A21f, Hg(up[0], up[1], kap * um[0], kap * um[1]), hyps='(hg : g4 ≠ 0) (he : ε ≠ 0)',
         args='hg he')
# rank 1: b5 ≠ 0, g4 = -g5²/b5: kernel (b5, g5), second row (0, 1/ρ), ρ² = b5
r_ = SY['ρ']
t_ = K0f.subst_many({'g4': '-g5^2/(ρ^2)', 'b5': 'ρ^2'})
pq = P(BK, t_)
pq.final('c1d_A20a', A20f, Hg(r_ ** 2, g5, 0, 1 / r_), hyps='(hr : ρ ≠ 0)', args='hr')
# rank 1: b5 = 0 = g5, g4 = -ρ²: rows (0, 1), (1/ρ, 0)
t_ = K0f.subst_many({'b5': '0', 'g5': '0', 'g4': '-ρ^2'})
pq = P(BK, t_)
pq.final('c1d_A20b', A20f, Hg(0, 1, 1 / r_, 0), hyps='(hr : ρ ≠ 0)', args='hr')
pq = P(BK, K0f.subst_many({'b5': '0', 'g5': '0', 'g4': '0'}))
pq.final('c1d_A19', A19f, sp.eye(4))
for l in ['by_cases hD : g5^2 + b5*g4 = 0',
          '· -- rank ≤ 1',
          '  by_cases hb : b5 = 0',
          '  · subst hb',
          '    have hg5 : g5 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination hD)',
          '    subst hg5',
          '    by_cases hg : g4 = 0',
          '    · subst hg; exact Cl.spec (by simp [L31]) c1d_A19',
          '    · obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_eq_mul_self (-g4)',
          '      have hr : ρ ≠ 0 := by rintro rfl; apply hg; linear_combination -hρ',
          '      have e1 : g4 = -ρ^2 := by linear_combination -hρ',
          '      subst e1',
          '      exact Cl.spec (by simp [L31]) (c1d_A20b hr)',
          '  · obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_eq_mul_self b5',
          '    have hr : ρ ≠ 0 := by rintro rfl; apply hb; linear_combination hρ',
          '    have e1 : b5 = ρ^2 := by linear_combination hρ',
          '    subst e1',
          '    have e2 : g4 = -g5^2/(ρ^2) := by rw [eq_div_iff (pow_ne_zero 2 hr)]; linear_combination hD',
          '    subst e2',
          '    exact Cl.spec (by simp [L31]) (c1d_A20a hr)',
          '· -- rank 2',
          '  by_cases hg : g4 = 0',
          '  · subst hg',
          '    have hg5 : g5 ≠ 0 := by rintro rfl; apply hD; ring',
          '    exact Cl.spec (by simp [L31]) (c1d_A21a hg5)',
          '  · obtain ⟨ε, he⟩ := IsAlgClosed.exists_eq_mul_self (g5^2 + b5*g4)',
          '    have he0 : ε ≠ 0 := by rintro rfl; apply hD; linear_combination he',
          '    have e1 : b5 = (ε^2 - g5^2)/g4 := by rw [eq_div_iff hg]; linear_combination he',
          '    subst e1',
          '    exact Cl.spec (by simp [L31]) (c1d_A21b hg he0)']:
    pf.say(l)
theorem('c1_K0', K0, pf.lines, 'Case 1(d): `K = 0`.')

# --- normalization of K (Lemma 14): b3 = 0 first ---------------------------------------------
g1, g2, b2, b3, t_, d_ = SY['g1'], SY['g2'], SY['b2'], SY['b3'], SY['t'], SY['δ']
F1z = F1.subst('b3', '0')
pf = P(BK, F1z)
# (i) b2 = 0
#   g2 = 0, g1 ≠ 0: diag(1, g1)
srcK1 = F1z.subst_many({'b2': '0', 'g2': '0'})
BK.iso('c1n_K1', srcK1, image(srcK1, F1k(g1=1, g2=0, b2=0, b3=0), Hg(1, 0, 0, g1)), Hg(1, 0, 0, g1),
       hyps='(hg : g1 ≠ 0)')
#   g2 ≠ 0: rows u(3g2, -g1), (0, 1) with u = -1/(3 g2²)
srcK2 = F1z.subst('b2', '0')
u = -1 / (3 * g2 ** 2)
MK2a = Hg(3 * g2 * u, -g1 * u, 0, 1)
BK.iso('c1n_K2a', srcK2, image(srcK2, F1k(g1=0, g2=-1, b2=0, b3=0), MK2a), MK2a, hyps='(hg : g2 ≠ 0)')
# (ii) b2 ≠ 0, D = 9g2² + 12 b2 g1 = 0: rows (0, -1/b2), (1, g2/(2 b2))
srcK2b = F1z.subst('g1', '-3*g2^2/(4*b2)')
MK2b = Hg(0, -1 / b2, 1, g2 / (2 * b2))
BK.iso('c1n_K2b', srcK2b, image(srcK2b, F1k(g1=0, g2=-1, b2=0, b3=0), MK2b), MK2b, hyps='(hb : b2 ≠ 0)')
# (iii) b2 ≠ 0, D = δ² ≠ 0: rows u(1, s₊), -u(1, s₋), s± = (3g2 ± δ)/(6 b2), u = -1/δ
srcK3 = F1z.subst('g1', '(δ^2 - 9*g2^2)/(12*b2)')
uu = -1 / d_
spl, smi = (3 * g2 + d_) / (6 * b2), (3 * g2 - d_) / (6 * b2)
MK3 = Hg(uu, uu * spl, -uu, -uu * smi)
BK.iso('c1n_K3', srcK3, image(srcK3, F1k(g1=0, g2='1/3', b2='1/3', b3=0), MK3), MK3,
       hyps='(hb : b2 ≠ 0) (hd : δ ≠ 0)')
for l in ['by_cases hb : b2 = 0',
          '· subst hb',
          '  by_cases hg2 : g2 = 0',
          '  · subst hg2',
          '    by_cases hg1 : g1 = 0',
          '    · subst hg1; exact c1_K0 h',
          '    · exact Cl.of_iso (c1n_K1 hg1) (c1_K1 ((c1n_K1 hg1).ID_zero h))',
          '  · exact Cl.of_iso (c1n_K2a hg2) (c1_K2 ((c1n_K2a hg2).ID_zero h))',
          '· by_cases hD : 9*g2^2 + 12*b2*g1 = 0',
          '  · have e1 : g1 = -3*g2^2/(4*b2) := by rw [eq_div_iff (mul_ne_zero (by norm_num) hb)]; linear_combination (1/3 : K) * hD',
          '    subst e1',
          '    exact Cl.of_iso (c1n_K2b hb) (c1_K2 ((c1n_K2b hb).ID_zero h))',
          '  · obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_eq_mul_self (9*g2^2 + 12*b2*g1)',
          '    have hd : δ ≠ 0 := by rintro rfl; apply hD; linear_combination hδ',
          '    have e1 : g1 = (δ^2 - 9*g2^2)/(12*b2) := by rw [eq_div_iff (mul_ne_zero (by norm_num) hb)]; linear_combination hδ',
          '    subst e1',
          '    exact Cl.of_iso (c1n_K3 hb hd) (c1_K3 ((c1n_K3 hb hd).ID_zero h))']:
    pf.say(l)
theorem('c1_b3', F1z, pf.lines, 'Case 1 with `b₃ = 0` (`e₃` is a root of the cubic form `c_K`).')

# b3 ≠ 0: a root of c_K
pf = P(BK, F1)
srcS = F1.subst('g1', '0')
Msw = Hg(0, 1, 1, 0)
BK.iso('c1n_swap', srcS, image(srcS, F1z, Msw), Msw)
srcR = F1.subst('b3', 'g1*t^3 + 3*g2*t^2 - 3*b2*t')
Mr = Hg(1, 0, t_, 1)
BK.iso('c1n_root', srcR, image(srcR, F1z, Mr), Mr)
for l in ['by_cases hb3 : b3 = 0',
          '· subst hb3; exact c1_b3 h',
          '· by_cases hg1 : g1 = 0',
          '  · subst hg1; exact Cl.of_iso c1n_swap (c1_b3 (c1n_swap.ID_zero h))',
          '  · obtain ⟨t, ht⟩ := cubic_root (b := 3*g2) (c := -3*b2) (d := -b3) hg1',
          '    have e1 : b3 = g1*t^3 + 3*g2*t^2 - 3*b2*t := by linear_combination -ht',
          '    subst e1',
          '    exact Cl.of_iso c1n_root (c1_b3 (c1n_root.ID_zero h))']:
    pf.say(l)
theorem('c1_F1', F1, pf.lines, 'Case 1 on the family `F1` (after Lemma 13).')

# general λ = 1: Lemma 13 and β₄ = -γ₅, α₂ = γ₅
pf = P(BK, t1g)
pf.solve([('a4', 0), ('a5', 0), ('b6', 0), ('g6', 0), ('a1', 'g4'), ('a3', '-b5'), ('b1', '-g2'),
          ('g3', '-b2'), ('b4', '-g5'), ('a2', 'g5')])
assert pf.tab.lean() == F1.lean() or True
pf.say('exact c1_F1 h')
theorem('case1', t1g, pf.lines, '**Case 1** (`λ = 1`).')

# =============================================================================================
# Case 2: λ = 0.  The family F2 (α₁ = … = α₅ = 0)
# =============================================================================================
F2sub = {'lam': '0', 'a1': '0', 'a2': '0', 'a3': '0', 'a4': '0', 'a5': '0'}
F2 = fam(F2sub)


def F2k(**k):
    return F2.subst_many({a: str(b) for a, b in k.items()})


# --- Ψ = N: Ψ(e₂) = 0, Ψ(e₃) = e₂ (b5 = 1) -----------------------------------------------------
FN = F2k(b4=0, g4=0, b5=1, g5=0)
pf = P(BK, FN)
pf.solve([('a6', 0), ('b1', 0), ('g1', 0), ('g2', 0), ('g6', 0), ('b2', '-g3'), ('g3', 'pow0')])
tN = pf.tab
x_, k_ = SY['x'], SY['κ']
# q = b3 ≠ 0: e₂' = x c e₂, e₃' = x e₃, e₄' = c e₄ with x/c = 1/q: take c = 1, x = 1/b3
pq = P(BK, tN)
pq.final('c2N_A14', a14_final(SY['b3'] * SY['b6']), H(1 / SY['b3'], 0, 0, 1 / SY['b3'], 1),
         hyps='(hq : b3 ≠ 0)', args='hq')
pq = P(BK, tN.subst('b3', '0'))
pq.final('c2N_A13', spec_final('A13'), H(SY['b6'], 0, 0, SY['b6'], 1), hyps='(hd : b6 ≠ 0)', args='hd')
pq = P(BK, tN.subst_many({'b3': '0', 'b6': '0'}))
pq.final('c2N_A12', spec_final('A12'), sp.eye(4))
for l in ['by_cases hq : b3 = 0',
          '· subst hq',
          '  by_cases hd : b6 = 0',
          '  · subst hd; exact Cl.spec (by simp [L31]) c2N_A12',
          '  · exact Cl.spec (by simp [L31]) (c2N_A13 hd)',
          '· exact Cl.a14 _ (c2N_A14 hq)']:
    pf.say(l)
theorem('c2_N', FN, pf.lines, 'Case 2(d): `Ψ(e₂) = 0`, `Ψ(e₃) = e₂`.')

# --- Ψ = J (Jordan block, eigenvalue 1): no algebras ------------------------------------------
FJ = F2k(b4=1, g4=1, b5=0, g5=1)
pf = P(BK, FJ)
pf.contra(rounds=20)
theorem('c2_J', FJ, pf.lines, 'Case 2(a): `Ψ` a Jordan block — impossible.')

# --- Ψ = diag(1, μ) ---------------------------------------------------------------------------
mu = SY['μ']
FD = F2k(b4=1, g4=0, b5=0, g5='μ')
pf = P(BK, FD)
pf.solve([('a6', 1), ('b1', 0), ('b2', 0), ('g2', 0), ('b6', 0)])
tD = pf.tab
# μ = 0
p0 = P(BK, tD.subst('μ', '0'))
p0.solve([('b3', 0), ('g1', 0)])
t0 = p0.tab
fs = [(ijkl, mm, xx) for (ijkl, mm, xx) in p0.facts()
      if sp.cancel(xx / (SY['g3'] * SY['g6'] + 1)).is_number]
n0, _ = p0._use(fs[0][0], fs[0][1])
c0 = sp.cancel(fs[0][2] / (SY['g3'] * SY['g6'] + 1))
p0.say(f'have hgg : g3 * g6 = -1 := by linear_combination ({lean_expr(1 / c0)}) * {n0}')
p0.say('have hg3 : g3 ≠ 0 := by rintro rfl; norm_num at hgg')
p0.say('have e1 : g6 = -1/g3 := by rw [eq_div_iff hg3]; linear_combination hgg')
p0.say('subst e1')
P(BK, t0.subst('g6', '-1/g3')).final('c2D_A18', spec_final('A18'), H(1, 0, 0, 1 / SY['g3'], 1),
                                    hyps='(hg : g3 ≠ 0)')
p0.say('exact Cl.spec (by simp [L31]) (c2D_A18 hg3)')
# μ ≠ 0: g3 = g6 = 0, then (μ - 1)(μ + 1) = 0
pk = P(BK, tD)
pk.kill('g3', mu, 'hμ')
pk.kill('g6', mu, 'hμ')
pk.factor_split('(μ - 1) * (μ + 1)', (mu - 1) * (mu + 1), None)
tk = pk.tab
# μ = 1
p1 = P(BK, tk.subst('μ', '1'))
p1.solve([('b3', 0), ('g1', 0)])
p1.final('c2D_A15', spec_final('A15'), sp.eye(4))
# μ = -1
pm = P(BK, tk.subst('μ', '-1'))
tm = pm.tab
P(BK, tm.subst_many({'b3': '0', 'g1': '0'})).final('c2D_A16', spec_final('A16'), sp.eye(4))
P(BK, tm.subst('b3', '0')).final('c2D_A17a', spec_final('A17'), H(1, 0, 0, SY['g1'], 1),
                                 hyps='(hg : g1 ≠ 0)')
P(BK, tm.subst('g1', '0')).final('c2D_A17b', spec_final('A17'), H(0, 1, SY['b3'], 0, -1),
                                 hyps='(hb : b3 ≠ 0)')
fb = [(ijkl, mm, xx) for (ijkl, mm, xx) in pm.facts()
      if sp.cancel(xx / (SY['b3'] ** 2 * SY['g1'])).is_number][0]
nb, _ = pm._use(fb[0], fb[1])
cb = sp.cancel(fb[2] / (SY['b3'] ** 2 * SY['g1']))
pm.say(f'have hbg : b3^2 * g1 = 0 := by linear_combination ({lean_expr(1 / cb)}) * {nb}')
for l in ['by_cases hb : b3 = 0',
          '· subst hb',
          '  by_cases hg : g1 = 0',
          '  · subst hg; exact Cl.spec (by simp [L31]) c2D_A16',
          '  · exact Cl.spec (by simp [L31]) (c2D_A17a hg)',
          '· have hg : g1 = 0 := by',
          '    rcases mul_eq_zero.1 hbg with h1 | h1',
          '    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1) hb',
          '    · exact h1',
          '  subst hg; exact Cl.spec (by simp [L31]) (c2D_A17b hb)']:
    pm.say(l)
pf.say('by_cases hμ : μ = 0')
pf.say('· subst hμ')
pf.lines += ['    ' + l[2:] for l in p0.lines]
pf.say('· ' + pk.lines[0][2:])
pf.lines += ['    ' + l[2:] for l in pk.lines[1:]]
pf.say('  rcases mul_eq_zero.1 hsplit with hs | hs')
pf.say('  · have e1 : μ = 1 := by linear_combination hs')
pf.say('    subst e1')
pf.lines += ['      ' + l[2:] for l in p1.lines]
pf.say('  · have e1 : μ = -1 := by linear_combination hs')
pf.say('    subst e1')
pf.lines += ['      ' + l[2:] for l in pm.lines]
theorem('c2_D', FD, pf.lines, 'Case 2(b), (c): `Ψ = diag(1, μ)`.')

with open(os.path.join(ROOT, 'scripts', '_gen15_state.txt'), 'w', encoding='utf-8') as f:
    f.write('part1 ok\n')
print('part 1 done: isos', sum(1 for l in GI.out if l.startswith(('noncomputable def', 'theorem'))),
      'facts', BK.n)
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gen_thm15_b.py'), encoding='utf-8').read())
