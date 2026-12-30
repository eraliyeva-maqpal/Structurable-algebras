"""Generator of the completeness proof of Theorem 12 (type (2,2)).

Writes
* Structurable/Section2Thm12Iso.lean — every change of basis of the proof (`isoOfVecs`),
  each checked here with sympy before it is emitted;
* Structurable/Section2Thm12.lean — values of `ID` used in the proof and the case analysis.

Tables are kept as Lean strings per field (so that `subst` in Lean produces exactly the
strings used in the generated lemmas) together with their sympy values.
"""
import sympy as sp, sys, os, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from complete_lib import *
from t22_model import prod22, params_of, S22, names

SYM = {n: sp.Symbol(n) for n in names}
SYM.update({'β': sp.Symbol('β'), 'μ': sp.Symbol('μ'), 'ν': sp.Symbol('ν'), 'λ': sp.Symbol('λ')})
S = SYM


class Tab:
    """A T22 table: 17 fields, each a Lean string with a sympy value."""

    def __init__(self, fields, beta=None):
        self.f = [str(x) for x in fields]
        self.beta = beta

    def val(self):
        return [sp.sympify(x.replace('^', '**'), locals=SYM) for x in self.f]

    def c(self):
        b = 0 if self.beta is None else sp.sympify(self.beta, locals=SYM)
        return prod22(self.val(), b)

    def lean(self):
        P = '⟨' + ', '.join('(' + x + ')' for x in self.f) + '⟩'
        return f'T22b {P} ({self.beta})' if self.beta is not None else f'T22 {P}'

    def free(self):
        vs = set()
        for x in self.f + ([self.beta] if self.beta else []):
            vs |= {str(s) for s in sp.sympify(x.replace('^', '**'), locals=SYM).free_symbols}
        order = names + ['β', 'μ', 'ν', 'λ']
        return [v for v in order if v in vs]

    def subst(self, var, val_lean):
        pat = re.compile(r'(?<![\w₀-₉])' + re.escape(var) + r'(?![\w₀-₉])')
        g = lambda x: pat.sub('(' + val_lean + ')', x)
        return Tab([g(x) for x in self.f], None if self.beta is None else g(self.beta))

    def binders(self):
        vs = self.free()
        return '{' + ' '.join(vs) + ' : K}' if vs else ''


def general():
    return Tab(names)


SIMP = 'T22, prod22, T22b, prod22b'
G = Gen(SIMP)   # facts and case theorems (Section2Thm12.lean)
GI = Gen(SIMP)  # changes of basis (Section2Thm12Iso.lean)


def iso(name, src, tgt, M, hyps=''):
    """Change of basis src -> tgt (a Tab, or a Spec name for a final algebra)."""
    if isinstance(tgt, str):
        tc, ts = spec_table(tgt)
        GI.iso(name, src.binders(), src.lean(), src.c(), S22, None, tc, ts, M, hyps=hyps,
               final_spec=tgt)
    else:
        GI.iso(name, src.binders(), src.lean(), src.c(), S22, tgt.lean(), tgt.c(), S22, M,
               hyps=hyps)


FACT_N = [0]


def facts(tab, inst, tag):
    res = []
    for (ijkl, m) in inst:
        FACT_N[0] += 1
        nm = f'{tag}_f{FACT_N[0]}'
        poly = G.fact(nm, tab.binders(), tab.lean(), tab.c(), S22, ijkl, m)
        res.append((nm, sp.expand(poly)))
    return res


def certificate(fs, target):
    cs = sp.symbols(f'c0:{len(fs)}')
    expr = sp.expand(target - sum(c * f for c, (_, f) in zip(cs, fs)))
    allsyms = sorted(expr.free_symbols - set(cs), key=str)
    eqs = sp.Poly(expr, *allsyms).coeffs() if allsyms else [expr]
    sol = sp.solve(eqs, cs, dict=True)
    if not sol:
        return None
    return [sp.sympify(sol[0].get(c, 0)).subs({cc: 0 for cc in cs}) for c in cs]


def lc(fs, coeffs):
    terms = [f'({lean_expr(c)}) * {n}' for (n, _), c in zip(fs, coeffs) if c != 0]
    return ' + '.join(terms) if terms else '0'


class Proof:
    def __init__(self, tab, tag):
        self.tab, self.tag, self.lines = tab, tag, []

    def say(self, s):
        self.lines.append('  ' + s)

    def derive(self, inst, sols):
        fs = facts(self.tab, inst, self.tag)
        for (n, _) in fs:
            self.say(f'have {n} := {n} h')
        for var, val in sols:
            v = sp.sympify(str(val).replace('^', '**'), locals=SYM)
            cf = certificate(fs, SYM[var] - v)
            assert cf is not None, (self.tag, var, val, [str(f) for _, f in fs])
            vl = lean_expr(v)[1:-1]
            self.say(f'have e_{var}_{FACT_N[0]} : {var} = {vl} := by linear_combination {lc(fs, cf)}')
            self.say(f'subst {var}')
            fs = [(n, sp.expand(f.subs(SYM[var], v))) for n, f in fs]
            self.tab = self.tab.subst(var, vl)
        return fs


def case_tab(fixed):
    t = general()
    for var, val in fixed:
        t = t.subst(var, val)
    return t


def theorem(name, tab, concl, proof_lines):
    G.w(f'theorem {name} {tab.binders()}')
    G.w(f'    (h : ∀ x y z w : TAlg ({tab.lean()}), ID (sig ({tab.lean()})) x y z w = 0) :')
    G.w(f'    {concl} := by')
    for l in proof_lines:
        G.w(l)
    G.w()


def disj(src_lean, specs):
    return ' ∨ '.join(f'Nonempty (IsoInv (sig ({src_lean})) (sig (Paper.{s}.tableK K)))' for s in specs)


def stage_iso(name, subs, M, want, hyps=''):
    src = case_tab(subs)
    cn = new_table(src.c(), M)
    P1, bad = params_of(cn)
    assert not bad, (name, bad)
    for idx, v in want.items():
        assert sp.simplify(P1[names.index(idx)] - v) == 0, (name, idx, P1[names.index(idx)])
    iso(name, src, Tab([lean_expr(x)[1:-1] for x in P1]), M, hyps=hyps)


# ---------------------------------------------------------------------------------------------
# Stage 1: e₂e₂ = a e₁ with a ∈ {0, 1}
# ---------------------------------------------------------------------------------------------
gb = Tab(names, beta='β')
src = gb.subst('a', 'μ^2 - β^2/4')
M = [[1, 0, 0, 0], [-S['β'] / (2 * S['μ']), 1 / S['μ'], 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
P1, bad = params_of(new_table(src.c(), M)); assert not bad and P1[0] == 1
iso('st1_ne', src, Tab([lean_expr(x)[1:-1] for x in P1]), M, hyps='(hμ : μ ≠ 0)')
src = gb.subst('a', '-β^2/4')
M = [[1, 0, 0, 0], [-S['β'] / 2, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
P1, bad = params_of(new_table(src.c(), M)); assert not bad and P1[0] == 0
iso('st1_eq', src, Tab([lean_expr(x)[1:-1] for x in P1]), M)

# ---------------------------------------------------------------------------------------------
# Stage 2: L ∈ {Id, diag(1,-1)} (a = 1), L ∈ {0, N} (a = 0)
# ---------------------------------------------------------------------------------------------
stage_iso('st2_flip', [('a', '1'), ('l33', '-1'), ('l43', '0'), ('l34', '0'), ('l44', '-1')],
          [[1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
          {'a': 1, 'l33': 1, 'l43': 0, 'l34': 0, 'l44': 1})
stage_iso('st2_d1', [('a', '1'), ('l44', '-l33'), ('l43', '(1 - l33^2)/l34')],
          [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, S['l34'], 1 - S['l33']], [0, 0, S['l34'], -1 - S['l33']]],
          {'a': 1, 'l33': 1, 'l43': 0, 'l34': 0, 'l44': -1}, hyps='(h34 : l34 ≠ 0)')
stage_iso('st2_d2', [('a', '1'), ('l33', '1'), ('l34', '0'), ('l44', '-1')],
          [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, S['l43']], [0, 0, 0, 1]],
          {'a': 1, 'l33': 1, 'l43': 0, 'l34': 0, 'l44': -1})
stage_iso('st2_d3', [('a', '1'), ('l33', '-1'), ('l34', '0'), ('l44', '1')],
          [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, -2, S['l43']]],
          {'a': 1, 'l33': 1, 'l43': 0, 'l34': 0, 'l44': -1})
stage_iso('st2_n1', [('a', '0'), ('l44', '-l33'), ('l43', '-l33^2/l34')],
          [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, S['l34'], -S['l33']], [0, 0, 0, 1]],
          {'a': 0, 'l33': 0, 'l43': 0, 'l34': 1, 'l44': 0}, hyps='(h34 : l34 ≠ 0)')
stage_iso('st2_n2', [('a', '0'), ('l33', '0'), ('l34', '0'), ('l44', '0')],
          [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, S['l43']], [0, 0, 1, 0]],
          {'a': 0, 'l33': 0, 'l43': 0, 'l34': 1, 'l44': 0}, hyps='(h43 : l43 ≠ 0)')

LSQ = facts(general(), [((2, 0, 1, 1), 2), ((2, 0, 1, 1), 3), ((3, 0, 1, 1), 2), ((3, 0, 1, 1), 3)], 'lsq')

# ---------------------------------------------------------------------------------------------
# Case 1: a = 1, L = Id
# ---------------------------------------------------------------------------------------------
t1 = case_tab([('a', '1'), ('l33', '1'), ('l43', '0'), ('l34', '0'), ('l44', '1')])
pf = Proof(t1, 'c1')
pf.derive([((1, 0, 2, 2), 2), ((0, 1, 2, 1), 0), ((0, 1, 2, 1), 1)], [('p3', 0), ('q3', 0)])
pf.derive([((1, 0, 3, 3), 3), ((0, 1, 3, 1), 0), ((0, 1, 3, 1), 1)], [('p4', 0), ('q4', 0)])
pf.derive([((2, 1, 2, 0), 0)], [('u1', 'u2')])
pf.derive([((3, 1, 3, 0), 0)], [('v1', 'v2')])
pf.derive([((2, 0, 1, 3), 0)], [('w1', 'w2')])
pf.derive([((0, 2, 3, 2), 2), ((0, 2, 3, 2), 3), ((0, 3, 2, 3), 2)],
          [('w2', '-r3*r4/2'), ('u2', 'r4^2/2'), ('v2', 'r3^2/2')])
tf = pf.tab
iso('c1_B09', tf.subst('r3', '0').subst('r4', '0'), 'B09', sp.eye(4))
iso('c1_B10a', tf, 'B10', [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, S['r3'], S['r4']], [0, 0, 0, 1 / S['r3']]],
    hyps='(hr : r3 ≠ 0)')
iso('c1_B10b', tf.subst('r3', '0'), 'B10', [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, S['r4']], [0, 0, -1 / S['r4'], 0]],
    hyps='(hr : r4 ≠ 0)')
pf.say('by_cases hr3 : r3 = 0')
pf.say('· subst hr3')
pf.say('  by_cases hr4 : r4 = 0')
pf.say('  · subst hr4; exact Or.inl c1_B09')
pf.say('  · exact Or.inr (c1_B10b hr4)')
pf.say('· exact Or.inr (c1_B10a hr3)')
theorem('case1', t1, disj(t1.lean(), ['B09', 'B10']), pf.lines)

# ---------------------------------------------------------------------------------------------
# Case 2: a = 1, L = diag(1, -1)
# ---------------------------------------------------------------------------------------------
t2 = case_tab([('a', '1'), ('l33', '1'), ('l43', '0'), ('l34', '0'), ('l44', '-1')])
pf = Proof(t2, 'c2')
pf.derive([((1, 0, 2, 2), 2), ((0, 1, 2, 1), 0), ((0, 1, 2, 1), 1)], [('p3', 0), ('q3', 0)])
pf.derive([((1, 0, 3, 3), 3), ((0, 3, 1, 1), 0), ((0, 3, 1, 1), 1)], [('p4', 0), ('q4', 0)])
pf.derive([((2, 3, 1, 0), 3), ((3, 2, 1, 0), 2)], [('r4', 0), ('r3', 0)])
pf.derive([((0, 2, 3, 2), 2), ((0, 2, 3, 2), 3), ((0, 3, 2, 3), 2), ((0, 3, 2, 3), 3)],
          [('w1', 0), ('w2', 0), ('u1', 'u2'), ('v1', '-v2')])
tf = pf.tab
iso('c2_B11', tf.subst('u2', '0').subst('v2', '0'), 'B11', sp.eye(4))
iso('c2_B12a', tf.subst('u2', 'μ^2').subst('v2', '0'), 'B12',
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1 / S['μ'], 0], [0, 0, 0, 1]], hyps='(hμ : μ ≠ 0)')
iso('c2_B12b', tf.subst('u2', '0').subst('v2', '-ν^2'), 'B12',
    [[1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, 1 / S['ν']], [0, 0, 1, 0]], hyps='(hν : ν ≠ 0)')
iso('c2_B13', tf.subst('u2', 'μ^2').subst('v2', '-ν^2'), 'B13',
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1 / S['μ'], 0], [0, 0, 0, 1 / S['ν']]],
    hyps='(hμ : μ ≠ 0) (hν : ν ≠ 0)')
for l in ['by_cases hu : u2 = 0',
          '· subst hu',
          '  by_cases hv : v2 = 0',
          '  · subst hv; exact Or.inl c2_B11',
          '  · obtain ⟨ν, hν⟩ := IsAlgClosed.exists_eq_mul_self (-v2)',
          '    have hν0 : ν ≠ 0 := by rintro rfl; apply hv; linear_combination -hν',
          '    obtain rfl : v2 = -ν^2 := by linear_combination -hν',
          '    exact Or.inr (Or.inl (c2_B12b hν0))',
          '· obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_eq_mul_self u2',
          '  have hμ0 : μ ≠ 0 := by rintro rfl; apply hu; linear_combination hμ',
          '  obtain rfl : u2 = μ^2 := by linear_combination hμ',
          '  by_cases hv : v2 = 0',
          '  · subst hv; exact Or.inr (Or.inl (c2_B12a hμ0))',
          '  · obtain ⟨ν, hν⟩ := IsAlgClosed.exists_eq_mul_self (-v2)',
          '    have hν0 : ν ≠ 0 := by rintro rfl; apply hv; linear_combination -hν',
          '    obtain rfl : v2 = -ν^2 := by linear_combination -hν',
          '    exact Or.inr (Or.inr (c2_B13 hμ0 hν0))']:
    pf.say(l)
theorem('case2', t2, disj(t2.lean(), ['B11', 'B12', 'B13']), pf.lines)

# ---------------------------------------------------------------------------------------------
# Cases 3 and 4 (changes of basis in Section2Thm12IsoB.lean)
# ---------------------------------------------------------------------------------------------
GI_A = GI
GI = Gen(SIMP)


def derive_sq(pf, inst, var):
    """A fact c * var^2 = 0 gives var = 0."""
    fs = facts(pf.tab, inst, pf.tag)
    (n, f), = fs
    c = sp.simplify(f / SYM[var] ** 2)
    assert c.is_number and c != 0, (pf.tag, var, f)
    pf.say(f'have {n} := {n} h')
    pf.say(f'obtain rfl : {var} = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 '
           f'(by linear_combination ({lean_expr(1 / c)}) * {n})')
    pf.tab = pf.tab.subst(var, '0')


# Case 3: a = 0, L = 0
t3 = case_tab([('a', '0'), ('l33', '0'), ('l43', '0'), ('l34', '0'), ('l44', '0')])
# normalization of the functional q (q3, q4) to (0, 1)
def q_norm(name, subs, M, hyps):
    src = t3
    for var, val in subs:
        src = src.subst(var, val)
    P1, bad = params_of(new_table(src.c(), M)); assert not bad, (name, bad)
    want = {'a': 0, 'l33': 0, 'l43': 0, 'l34': 0, 'l44': 0, 'q3': 0, 'q4': 1}
    for idx, v in want.items():
        assert sp.simplify(P1[names.index(idx)] - v) == 0, (name, idx, P1[names.index(idx)])
    iso(name, src, Tab([lean_expr(x)[1:-1] for x in P1]), M, hyps=hyps)

q_norm('st3_q1', [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, -S['q3'] / S['q4']], [0, 0, 0, 1 / S['q4']]],
       '(hq : q4 ≠ 0)')
q_norm('st3_q2', [('q4', '0')], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1 / S['q3'], 0]],
       '(hq : q3 ≠ 0)')

# (b) q = (0, 1)
t3b = t3.subst('q3', '0').subst('q4', '1')
pf = Proof(t3b, 'c3b')
pf.derive([((0, 2, 1, 1), 1), ((0, 3, 1, 1), 1)], [('p3', 0), ('p4', 0)])
pf.derive([((2, 1, 2, 0), 1), ((3, 1, 3, 0), 1), ((2, 0, 1, 3), 1)], [('u1', 0), ('v1', 1), ('w1', 0)])
derive_sq(pf, [((0, 2, 3, 2), 3)], 'r4')
fs = facts(pf.tab, [((0, 3, 2, 3), 2)], pf.tag)
(nr, fr), = fs
assert sp.expand(fr - 6 * (S['r3'] ** 2 - 1)) == 0, fr
pf.say(f'have {nr} := {nr} h')
pf.say(f'have hr : (r3 - 1) * (r3 + 1) = 0 := by linear_combination (1/6) * {nr}')
pf.say('rcases mul_eq_zero.1 hr with hr | hr')
base = pf.tab
res = {}
for eps, spec, hyp in [(1, 'B05', 'r3 - 1 = 0'), (-1, 'B04', 'r3 + 1 = 0')]:
    sub = Proof(base.subst('r3', str(eps)), f'c3b{"p" if eps == 1 else "m"}')
    sub.say(f'obtain rfl : r3 = {eps} := by linear_combination hr')
    sub.derive([((3, 3, 3, 0), 1), ((2, 3, 2, 0), 1), ((3, 3, 2, 0), 1)],
               [('v2', 0), ('u2', 0), ('w2', 0)])
    iso(f'c3b_{spec}', sub.tab, spec, sp.eye(4))
    sub.say(f'exact {"Or.inr" if spec == "B05" else "Or.inl"} c3b_{spec}')
    res[spec] = sub.lines
pf.say('· ' + res['B05'][0].strip())
pf.lines += ['  ' + l for l in res['B05'][1:]]
pf.say('· ' + res['B04'][0].strip())
pf.lines += ['  ' + l for l in res['B04'][1:]]
theorem('case3b', t3b, disj(t3b.lean(), ['B04', 'B05']), pf.lines)

# (a) q = 0
t3a = t3.subst('q3', '0').subst('q4', '0')
pf3a = Proof(t3a, 'c3a')
pf3a.derive([((0, 2, 1, 1), 1), ((0, 3, 1, 1), 1)], [('p3', 0), ('p4', 0)])
pf3a.derive([((2, 1, 2, 0), 1), ((3, 1, 3, 0), 1), ((2, 0, 1, 3), 1)], [('u1', 0), ('v1', 0), ('w1', 0)])
derive_sq(pf3a, [((0, 2, 3, 2), 3)], 'r4')
derive_sq(pf3a, [((0, 3, 2, 3), 2)], 'r3')
tg = pf3a.tab   # the symmetric form g = [[u2, w2], [w2, v2]] with values in ⟨e₂⟩
G.w('/-- The tables of case 3(a): `e₃e₃ = u e₂`, `e₃e₄ = e₄e₃ = w e₂`, `e₄e₄ = v e₂`. -/')
iso('c3a_B02', tg.subst('u2', 'μ^2').subst('v2', 'w2^2/μ^2'), 'B02',
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1 / S['μ'], 0], [0, 0, -S['w2'] / S['μ'] ** 2, 1]],
    hyps='(hμ : μ ≠ 0)')
iso('c3a_B03', tg.subst('u2', 'μ^2').subst('v2', 'ν^2 + w2^2/μ^2'), 'B03',
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1 / S['μ'], 0], [0, 0, -S['w2'] / (S['μ'] ** 2 * S['ν']), 1 / S['ν']]],
    hyps='(hμ : μ ≠ 0) (hν : ν ≠ 0)')
iso('c3a_B01', tg.subst('u2', '0').subst('v2', '0').subst('w2', '0'), 'B01', sp.eye(4))
gform = lambda u, v, w_: tg.subst('u2', 'ZU').subst('v2', 'ZV').subst('w2', 'ZW').subst('ZU', u).subst('ZV', v).subst('ZW', w_)
# swap e₃, e₄ and the change e₃ ± e₄
cn = new_table(gform('0', 'v2', 'w2').c(), [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
iso('c3a_swap', gform('0', 'v2', 'w2'), gform('v2', '0', 'w2'),
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
iso('c3a_pm', gform('0', '0', 'w2'), gform('2*w2', '-2*w2', '0'),
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 1], [0, 0, 1, -1]])

# Case 4: a = 0, L = N
t4 = case_tab([('a', '0'), ('l33', '0'), ('l43', '0'), ('l34', '1'), ('l44', '0')])
pf = Proof(t4, 'c4')
pf.derive([((0, 2, 1, 1), 1)], [('p3', 0)])
pf.derive([((0, 1, 3, 1), 1)], [('p4', '3*q3')])
pf.derive([((2, 3, 1, 0), 2), ((3, 2, 1, 0), 2)], [('q3', 0), ('r4', 0)])
pf.derive([((3, 3, 1, 0), 2), ((1, 0, 3, 3), 2)], [('q4', 0), ('r3', 0)])
pf.derive([((2, 1, 2, 0), 1)], [('u1', 0)])
pf.derive([((0, 2, 3, 2), 2), ((0, 3, 2, 3), 2), ((0, 3, 2, 3), 3)], [('w1', 0), ('u2', 0), ('v1', 'w2')])
tf = pf.tab
iso('c4_B08', tf.subst('w2', 'μ^2'), 'B08',
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1 / S['μ'], 0], [0, 0, -S['v2'] / (2 * S['μ'] ** 3), 1 / S['μ']]],
    hyps='(hμ : μ ≠ 0)')
iso('c4_B07', tf.subst('w2', '0'), 'B07',
    [[1, 0, 0, 0], [0, S['v2'], 0, 0], [0, 0, S['v2'], 0], [0, 0, 0, 1]], hyps='(hv : v2 ≠ 0)')
iso('c4_B06', tf.subst('w2', '0').subst('v2', '0'), 'B06', sp.eye(4))
for l in ['by_cases hw : w2 = 0',
          '· subst hw',
          '  by_cases hv : v2 = 0',
          '  · subst hv; exact Or.inl c4_B06',
          '  · exact Or.inr (Or.inl (c4_B07 hv))',
          '· obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_eq_mul_self w2',
          '  have hμ0 : μ ≠ 0 := by rintro rfl; apply hw; linear_combination hμ',
          '  obtain rfl : w2 = μ^2 := by linear_combination hμ',
          '  exact Or.inr (Or.inr (c4_B08 hμ0))']:
    pf.say(l)
theorem('case4', t4, disj(t4.lean(), ['B06', 'B07', 'B08']), pf.lines)

# case 3(a) as a theorem on the g-form
G.w(f'''/-- Case 3(a) with `u ≠ 0`. -/
theorem c3a_gnz {{u2 v2 w2 : K}} (hu : u2 ≠ 0) :
    {disj(gform('u2', 'v2', 'w2').lean(), ['B02', 'B03'])} := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_eq_mul_self u2
  have hμ0 : μ ≠ 0 := by rintro rfl; apply hu; linear_combination hμ
  obtain rfl : u2 = μ^2 := by linear_combination hμ
  by_cases hd : v2 - w2^2/μ^2 = 0
  · obtain rfl : v2 = w2^2/μ^2 := by linear_combination hd
    exact Or.inl (c3a_B02 hμ0)
  · obtain ⟨ν, hν⟩ := IsAlgClosed.exists_eq_mul_self (v2 - w2^2/μ^2)
    have hν0 : ν ≠ 0 := by rintro rfl; apply hd; linear_combination hν
    obtain rfl : v2 = ν^2 + w2^2/μ^2 := by linear_combination hν
    exact Or.inr (c3a_B03 hμ0 hν0)

/-- Case 3(a): a symmetric bilinear form `g` on `𝒮` with values in `⟨e₂⟩`. -/
theorem c3a_g (u2 v2 w2 : K) :
    {disj(gform('u2', 'v2', 'w2').lean(), ['B01', 'B02', 'B03'])} := by
  by_cases hu : u2 = 0
  · subst hu
    by_cases hv : v2 = 0
    · subst hv
      by_cases hw : w2 = 0
      · subst hw; exact Or.inl c3a_B01
      · have h2 : (2 : K) * w2 ≠ 0 := mul_ne_zero two_ne_zero hw
        rcases c3a_gnz (v2 := -2*w2) (w2 := 0) h2 with ψ | ψ
        · exact Or.inr (Or.inl (ψ.map (c3a_pm).trans))
        · exact Or.inr (Or.inr (ψ.map (c3a_pm).trans))
    · rcases c3a_gnz (v2 := 0) (w2 := w2) hv with ψ | ψ
      · exact Or.inr (Or.inl (ψ.map (c3a_swap).trans))
      · exact Or.inr (Or.inr (ψ.map (c3a_swap).trans))
  · rcases c3a_gnz (v2 := v2) (w2 := w2) hu with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
''')
pf3a.say('exact c3a_g u2 v2 w2')
theorem('case3a', t3a, disj(t3a.lean(), ['B01', 'B02', 'B03']), pf3a.lines)

V = 'p3 q3 l33 l43 p4 q4 l34 l44 u1 u2 v1 v2 w1 w2 r3 r4'
G.w(f'''/-- Case 3 (`a = 0`, `L = 0`). -/
theorem case3 {t3.binders()}
    (h : ∀ x y z w : TAlg ({t3.lean()}), ID (sig ({t3.lean()})) x y z w = 0) :
    {disj(t3.lean(), ['B01', 'B02', 'B03', 'B04', 'B05'])} := by
  by_cases hq4 : q4 = 0
  · subst hq4
    by_cases hq3 : q3 = 0
    · subst hq3
      rcases case3a h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases case3b ((st3_q2 hq3).ID_zero h) with ψ | ψ
      · exact Or.inr (Or.inr (Or.inr (Or.inl (ψ.map ((st3_q2 hq3)).trans))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (ψ.map ((st3_q2 hq3)).trans))))
  · rcases case3b ((st3_q1 hq4).ID_zero h) with ψ | ψ
    · exact Or.inr (Or.inr (Or.inr (Or.inl (ψ.map ((st3_q1 hq4)).trans))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (ψ.map ((st3_q1 hq4)).trans))))
''')

GI_B = GI
GI = GI_A

# ---------------------------------------------------------------------------------------------
# Shape of an adapted table, stages 1 and 2, the final theorem (fixed Lean text)
# ---------------------------------------------------------------------------------------------
c0 = prod22([sp.Symbol(f'c{x}{y}{z}') for (x, y, z) in
             [(1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2),
              (1, 3, 3), (2, 2, 0), (2, 2, 1), (3, 3, 0), (3, 3, 1), (2, 3, 0), (2, 3, 1), (2, 3, 2),
              (2, 3, 3)]], sp.Symbol('c111'))
lines = []
for i in N4:
    for j in N4:
        for k in N4:
            val = c0[i][j][k]
            if i == 0:
                lines.append(f'  · exact (hl {j} {k}).trans (by simp [T22b, prod22b, prod22])')
                continue
            if j == 0:
                lines.append(f'  · exact (hr {i} {k}).trans (by simp [T22b, prod22b, prod22])')
                continue
            if val == sp.Symbol(f'c{i}{j}{k}'):
                lines.append('  · rfl')
                continue
            vl = sp.sstr(val)
            vl = re.sub(r'c(\d)(\d)(\d)', r'c \1 \2 \3', vl)
            # relation from parity at (j, i, k): s_k c_jik = s_j s_i c_ijk
            sk, si, sj = S22[k], S22[i], S22[j]
            if i == j:
                # s_k c = c with s_k = -1: c = 0
                assert sk == -1 and val == 0
                lines.append(f'  · have p := parity hinv {i} {j} {k}')
                lines.append('    simp only [hs0, hs1, hs2, hs3] at p')
                lines.append(f'    show c {i} {j} {k} = 0')
                lines.append('    linear_combination (-1/2 : K) * p')
            else:
                # c_ijk = s_k s_i s_j c_jik
                coef = sk * si * sj
                assert sp.expand(val - coef * sp.Symbol(f'c{j}{i}{k}')) == 0, (i, j, k, val)
                lines.append(f'  · have p := parity hinv {j} {i} {k}')
                lines.append('    simp only [hs0, hs1, hs2, hs3] at p')
                lines.append(f'    show c {i} {j} {k} = {vl}')
                lines.append(f'    linear_combination ({lean_expr(-si * sj)}) * p')
SHAPE = '\n'.join(('    · ' + l[4:]) if l.startswith('  · ') else ('      ' + l[4:]) for l in lines)

FIELDS = ('c 1 1 0, c 1 2 0, c 1 2 1, c 1 2 2, c 1 2 3, c 1 3 0, c 1 3 1, c 1 3 2, c 1 3 3, '
          'c 2 2 0, c 2 2 1, c 3 3 0, c 3 3 1, c 2 3 0, c 2 3 1, c 2 3 2, c 2 3 3')

FIXED = f'''
/-! ## Generalities -/

/-- The identity isomorphism. -/
def isoRefl {{A : Type*}} [NonUnitalNonAssocRing A] [Module K A] (σ : A →ₗ[K] A) : IsoInv σ σ where
  toLinearEquiv := LinearEquiv.refl K A
  map_mul' _ _ := rfl
  map_invol' _ := rfl

/-- An isomorphism transports the involution property. -/
theorem IsoInv.isInvolution {{A B : Type*}} [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] {{σA : A →ₗ[K] A}} {{σB : B →ₗ[K] B}}
    (φ : IsoInv σA σB) (h : IsInvolution σA) : IsInvolution σB where
  invol y := by
    obtain ⟨x, rfl⟩ := φ.toLinearEquiv.surjective y
    rw [← φ.map_invol', ← φ.map_invol', h.invol]
  antimul y y' := by
    obtain ⟨x, rfl⟩ := φ.toLinearEquiv.surjective y
    obtain ⟨x', rfl⟩ := φ.toLinearEquiv.surjective y'
    rw [← φ.map_mul', ← φ.map_invol', h.antimul, φ.map_mul', φ.map_invol', φ.map_invol']

/-- The involution `sig t` is anti-multiplicative on the basis. -/
theorem parity {{n : ℕ}} {{t : Table K n}} (hinv : IsInvolution (sig t)) (i j k : Fin n) :
    t.s k * t.c i j k = t.s i * t.s j * t.c j i k := by
  have := congrArg (fun x => coord x k) (hinv.antimul (e i) (e j))
  simp only [coord_sig, coord_mul, coord_mul', coord_e] at this
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
  linear_combination this

/-! ## The shape of an adapted table of type `(2,2)` (Lemma `decomp`) -/

theorem shape22 (c : Fin 4 → Fin 4 → Fin 4 → K) (s : Fin 4 → K)
    (hs0 : s 0 = 1) (hs1 : s 1 = 1) (hs2 : s 2 = -1) (hs3 : s 3 = -1)
    (hl : ∀ j k, c 0 j k = if j = k then 1 else 0) (hr : ∀ i k, c i 0 k = if i = k then 1 else 0)
    (hinv : IsInvolution (sig (⟨c, s⟩ : Table K 4))) :
    (⟨c, s⟩ : Table K 4) = T22b ⟨{FIELDS}⟩ (c 1 1 1) := by
  unfold T22b
  congr 1
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k
{SHAPE}
  · funext i
    fin_cases i <;> simp [hs0, hs1, hs2, hs3]

/-! ## Stage 1: `e₂e₂ = a e₁`, `a ∈ {{0, 1}}` -/

theorem stage1 (a {V} β : K) :
    ∃ a' p3' q3' l33' l43' p4' q4' l34' l44' u1' u2' v1' v2' w1' w2' r3' r4' : K,
      (a' = 0 ∨ a' = 1) ∧ Nonempty (IsoInv (sig (T22b ⟨a, {V.replace(' ', ', ')}⟩ β))
        (sig (T22 ⟨a', p3', q3', l33', l43', p4', q4', l34', l44', u1', u2', v1', v2', w1', w2', r3', r4'⟩))) := by
  by_cases hγ : a + β^2/4 = 0
  · obtain rfl : a = -β^2/4 := by linear_combination hγ
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, Or.inl rfl, ⟨st1_eq⟩⟩
  · obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_eq_mul_self (a + β^2/4)
    have hμ0 : μ ≠ 0 := by rintro rfl; apply hγ; linear_combination hμ
    obtain rfl : a = μ^2 - β^2/4 := by linear_combination hμ
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, Or.inr rfl, ⟨st1_ne hμ0⟩⟩

/-! ## Stage 2: the normal form of `L` (`L² = a·Id`) -/

/-- The four normal forms: `(a, L) = (1, Id), (1, diag(1,-1)), (0, 0), (0, N)`. -/
def NF (a l33 l43 l34 l44 : K) : Prop :=
  (a = 1 ∧ l33 = 1 ∧ l43 = 0 ∧ l34 = 0 ∧ l44 = 1) ∨ (a = 1 ∧ l33 = 1 ∧ l43 = 0 ∧ l34 = 0 ∧ l44 = -1) ∨
  (a = 0 ∧ l33 = 0 ∧ l43 = 0 ∧ l34 = 0 ∧ l44 = 0) ∨ (a = 0 ∧ l33 = 0 ∧ l43 = 0 ∧ l34 = 1 ∧ l44 = 0)

theorem stage2 (a {V} : K) (ha : a = 0 ∨ a = 1)
    (h : ∀ x y z w : TAlg (T22 ⟨a, {V.replace(' ', ', ')}⟩),
      ID (sig (T22 ⟨a, {V.replace(' ', ', ')}⟩)) x y z w = 0) :
    ∃ a' p3' q3' l33' l43' p4' q4' l34' l44' u1' u2' v1' v2' w1' w2' r3' r4' : K,
      NF a' l33' l43' l34' l44' ∧ Nonempty (IsoInv (sig (T22 ⟨a, {V.replace(' ', ', ')}⟩))
        (sig (T22 ⟨a', p3', q3', l33', l43', p4', q4', l34', l44', u1', u2', v1', v2', w1', w2', r3', r4'⟩))) := by
  have E1 := {LSQ[0][0]} h
  have E2 := {LSQ[1][0]} h
  have E3 := {LSQ[2][0]} h
  have E4 := {LSQ[3][0]} h
  rcases ha with rfl | rfl
  · by_cases h34 : l34 = 0
    · subst h34
      obtain rfl : l33 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination (1/2 : K) * E1)
      obtain rfl : l44 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination (1/2 : K) * E4)
      by_cases h43 : l43 = 0
      · subst h43
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)), ⟨isoRefl _⟩⟩
      · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)), ⟨st2_n2 h43⟩⟩
    · obtain rfl : l44 = -l33 := by
        have : l34 * (l33 + l44) = 0 := by linear_combination (1/2 : K) * E3
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h h34
        · linear_combination h
      obtain rfl : l43 = -l33^2/l34 := by rw [eq_div_iff h34]; linear_combination (1/2 : K) * E1
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)), ⟨st2_n1 h34⟩⟩
  · by_cases h34 : l34 = 0
    · subst h34
      have e33 : (l33 - 1) * (l33 + 1) = 0 := by linear_combination (1/2 : K) * E1
      have e44 : (l44 - 1) * (l44 + 1) = 0 := by linear_combination (1/2 : K) * E4
      rcases mul_eq_zero.1 e33 with h33 | h33 <;> rcases mul_eq_zero.1 e44 with h44 | h44
      · obtain rfl : l33 = 1 := by linear_combination h33
        obtain rfl : l44 = 1 := by linear_combination h44
        obtain rfl : l43 = 0 := by linear_combination (1/4 : K) * E2
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨isoRefl _⟩⟩
      · obtain rfl : l33 = 1 := by linear_combination h33
        obtain rfl : l44 = -1 := by linear_combination h44
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩), ⟨st2_d2⟩⟩
      · obtain rfl : l33 = -1 := by linear_combination h33
        obtain rfl : l44 = 1 := by linear_combination h44
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩), ⟨st2_d3⟩⟩
      · obtain rfl : l33 = -1 := by linear_combination h33
        obtain rfl : l44 = -1 := by linear_combination h44
        obtain rfl : l43 = 0 := by linear_combination (-1/4 : K) * E2
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨st2_flip⟩⟩
    · obtain rfl : l44 = -l33 := by
        have : l34 * (l33 + l44) = 0 := by linear_combination (1/2 : K) * E3
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h h34
        · linear_combination h
      obtain rfl : l43 = (1 - l33^2)/l34 := by rw [eq_div_iff h34]; linear_combination (1/2 : K) * E1
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩), ⟨st2_d1 h34⟩⟩
'''

FINAL = f'''
/-! ## Theorem 12 -/

/-- The algebras `B₀₁, …, B₁₃` of Theorem 7 (type `(2,2)`). -/
def B22 : List Spec := [Paper.B01, Paper.B02, Paper.B03, Paper.B04, Paper.B05, Paper.B06, Paper.B07,
  Paper.B08, Paper.B09, Paper.B10, Paper.B11, Paper.B12, Paper.B13]

theorem of_T22 (a {V} : K)
    (hNF : NF a l33 l43 l34 l44)
    (h : ∀ x y z w : TAlg (T22 ⟨a, {V.replace(' ', ', ')}⟩),
      ID (sig (T22 ⟨a, {V.replace(' ', ', ')}⟩)) x y z w = 0) :
    ∃ S ∈ B22, Nonempty (IsoInv (sig (T22 ⟨a, {V.replace(' ', ', ')}⟩)) (sig (S.tableK K))) := by
  rcases hNF with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rcases case1 h with h | h
    · exact ⟨_, by simp [B22], h⟩
    · exact ⟨_, by simp [B22], h⟩
  · rcases case2 h with h | h | h
    · exact ⟨_, by simp [B22], h⟩
    · exact ⟨_, by simp [B22], h⟩
    · exact ⟨_, by simp [B22], h⟩
  · rcases case3 h with h | h | h | h | h
    · exact ⟨_, by simp [B22], h⟩
    · exact ⟨_, by simp [B22], h⟩
    · exact ⟨_, by simp [B22], h⟩
    · exact ⟨_, by simp [B22], h⟩
    · exact ⟨_, by simp [B22], h⟩
  · rcases case4 h with h | h | h
    · exact ⟨_, by simp [B22], h⟩
    · exact ⟨_, by simp [B22], h⟩
    · exact ⟨_, by simp [B22], h⟩

/-- **Theorem 12 for tables.** An adapted table of type `(2,2)` (unit `e₁`, `e₁, e₂ ∈ ℋ`,
`e₃, e₄ ∈ 𝒮`) of a structurable algebra is isomorphic to one of `B₀₁, …, B₁₃`. -/
theorem thm12_table (t : Table K 4) (hs : ∀ i, t.s i = if (i : ℕ) < 2 then 1 else -1)
    (hl : ∀ (i : Fin 4) j k, (i : ℕ) = 0 → t.c i j k = if j = k then 1 else 0)
    (hr : ∀ i (j : Fin 4) k, (j : ℕ) = 0 → t.c i j k = if i = k then 1 else 0)
    (hinv : IsInvolution (sig t)) (hID : ∀ x y z w : TAlg t, ID (sig t) x y z w = 0) :
    ∃ S ∈ B22, Nonempty (IsoInv (sig t) (sig (S.tableK K))) := by
  obtain ⟨c, s⟩ := t
  have ht := shape22 c s (by simpa using hs 0) (by simpa using hs 1) (by simpa using hs 2)
    (by simpa using hs 3) (fun j k => hl 0 j k rfl) (fun i k => hr i 0 k rfl) hinv
  rw [ht] at hID ⊢
  obtain ⟨a, p3, q3, l33, l43, p4, q4, l34, l44, u1, u2, v1, v2, w1, w2, r3, r4, ha, ⟨φ⟩⟩ :=
    stage1 {' '.join('(' + f + ')' for f in FIELDS.split(', '))} (c 1 1 1)
  have h1 := φ.ID_zero hID
  obtain ⟨a', p3', q3', l33', l43', p4', q4', l34', l44', u1', u2', v1', v2', w1', w2', r3', r4', hN,
    ⟨ψ⟩⟩ := stage2 a p3 q3 l33 l43 p4 q4 l34 l44 u1 u2 v1 v2 w1 w2 r3 r4 ha h1
  obtain ⟨S, hS, ⟨χ⟩⟩ := of_T22 a' p3' q3' l33' l43' p4' q4' l34' l44' u1' u2' v1' v2' w1' w2' r3' r4'
    hN (ψ.ID_zero h1)
  exact ⟨S, hS, ⟨φ.trans (ψ.trans χ)⟩⟩

end Structurable.Th22C

namespace Structurable

open Module TAlg Th22C

/-- **Theorem 12** (`Th22`, completeness). Let `K` be an algebraically closed field of
characteristic `0` (the paper: `ℂ`). Every `4`-dimensional unital structurable algebra over `K`
of type `(2,2)` is isomorphic to one of `B₀₁, …, B₁₃`. -/
theorem thm12 {{K : Type*}} [Field K] [CharZero K] [IsAlgClosed K] {{A : Type*}} [NonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hA : finrank K A = 4) {{σ : A →ₗ[K] A}} (hS : IsStructurable σ) (htype : type σ = (2, 2)) :
    ∃ S ∈ B22, Nonempty (IsoInv σ (sig (S.tableK K))) := by
  have hh : finrank K (herm σ) = 2 := congrArg Prod.fst htype
  have h1 : (1 : A) ≠ 0 := by
    intro h10
    have : ∀ x : A, x = 0 := fun x => by rw [← mul_one x, h10, mul_zero]
    have : finrank K A = 0 := by
      rw [finrank_eq_zero_iff]
      intro x; exact ⟨1, one_ne_zero, by rw [this (1 • x)]⟩
    omega
  obtain ⟨t, hs, hl, hr, ⟨φ⟩⟩ := exists_iso_table hS.1 hA hh (by norm_num) h1
  have hID := φ.ID_zero ((isStructurable_iff_ID hS.1).1 hS)
  obtain ⟨S, hS', ⟨ψ⟩⟩ := thm12_table t hs hl hr (Th22C.IsoInv.isInvolution φ hS.1) hID
  exact ⟨S, hS', ⟨φ.trans ψ⟩⟩

end Structurable
'''

HDR = '''set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
'''

iso_file = '''import Structurable.Section2Complete
import Structurable.Section2Th22
import Structurable.Section5Prop23

''' + HDR + '''
/-!
# Theorem 12, completeness: the changes of basis (generated by `scripts/gen_thm12.py`)

Each definition is one change of basis of the proof of Theorem 12, given by the rows of an
invertible matrix (`isoOfVecs`); the theorems ending in an algebra name (`c1_B09`, …) end at
an algebra of the list of Theorem 7.
-/

namespace Structurable.Th22C

open TAlg Th22

variable {K : Type*} [Field K] [CharZero K]

/-- The general table with the extra coefficient `β` of `e₂` in `e₂e₂`. -/
def prod22b (P : P22 K) (β : K) : Fin 4 → Fin 4 → Fin 4 → K := fun i j k =>
  if i = 1 ∧ j = 1 ∧ k = 1 then β else prod22 P i j k

def T22b (P : P22 K) (β : K) : Table K 4 := ⟨prod22b P β, ![1, 1, -1, -1]⟩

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

''' + '\n'.join(GI.out) + '\nend Structurable.Th22C\n'

isoB_file = '''import Structurable.Section2Thm12Iso

''' + HDR + '''
/-!
# Theorem 12, completeness: the changes of basis of cases 3 and 4 (generated)
-/

namespace Structurable.Th22C

open TAlg Th22

variable {K : Type*} [Field K] [CharZero K]

''' + '\n'.join(GI_B.out) + '\nend Structurable.Th22C\n'

main_file = '''import Structurable.Section2Thm12IsoB

''' + HDR + '''
/-!
# Theorem 12 (`Th22`), completeness (generated by `scripts/gen_thm12.py`)

The proof of the paper, step by step:
* `shape22` — the shape of an adapted table (Lemma `decomp`);
* `stage1` — `e₂e₂ = a e₁` with `a ∈ {0, 1}`; `stage2` — `L² = a·Id` (`lsq_*`) and the normal
  forms `L ∈ {Id, diag(1,-1)}` (`a = 1`), `L ∈ {0, N}` (`a = 0`);
* `case1` … `case4` — the four cases; each `cN_fM` is one coordinate of one value
  `ID(eᵢ,eⱼ,e_k,e_l)` used in the paper;
* `thm12_table`, `thm12` — every unital structurable algebra of type `(2,2)` over an
  algebraically closed field of characteristic `0` is isomorphic to one of `B₀₁, …, B₁₃`.
-/

namespace Structurable.Th22C

open TAlg Th22

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

''' + '\n'.join(G.out) + FIXED + FINAL

open(os.path.join(ROOT, 'Structurable', 'Section2Thm12Iso.lean'), 'w', encoding='utf-8').write(iso_file)
open(os.path.join(ROOT, 'Structurable', 'Section2Thm12IsoB.lean'), 'w', encoding='utf-8').write(isoB_file)
open(os.path.join(ROOT, 'Structurable', 'Section2Thm12.lean'), 'w', encoding='utf-8').write(main_file)
print('isosA', sum(1 for l in GI_A.out if l.startswith(('noncomputable def', 'theorem'))),
      'isosB', sum(1 for l in GI_B.out if l.startswith(('noncomputable def', 'theorem'))), 'facts', FACT_N[0])