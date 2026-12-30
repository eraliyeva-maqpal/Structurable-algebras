"""Helpers for the completeness proofs (Theorems 11, 12, 15): structure constants of
4-dimensional tables with symbolic parameters, changes of basis, and emission of Lean code
for `isoOfVecs` (change of basis) and for values of `ID` on basis vectors."""
import sympy as sp
import re, os

N4 = range(4)
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')


def mul(c, x, y):
    return [sp.expand(sum(x[i] * y[j] * c[i][j][k] for i in N4 for j in N4)) for k in N4]


def sig_apply(s, x):
    return [s[i] * x[i] for i in N4]


def ID(c, s, x, y, z, t):
    m = lambda a, b: mul(c, a, b)
    sg = lambda a: sig_apply(s, a)
    def add(*vs):
        return [sp.expand(sum(v[k] for v in vs)) for k in N4]
    neg = lambda v: [-a for a in v]
    T1 = add(m(z, m(m(x, sg(y)), t)), m(z, m(m(t, sg(y)), x)), neg(m(z, m(m(t, sg(x)), y))),
             m(m(m(x, sg(y)), t), z), m(m(m(t, sg(y)), x), z), neg(m(m(m(t, sg(x)), y), z)),
             neg(m(m(m(x, sg(y)), t), sg(z))), neg(m(m(m(t, sg(y)), x), sg(z))),
             m(m(m(t, sg(x)), y), sg(z)), neg(m(m(x, sg(y)), m(z, t))),
             neg(m(m(x, sg(y)), m(t, z))), m(m(x, sg(y)), m(t, sg(z))),
             neg(m(m(m(z, t), sg(y)), x)), neg(m(m(m(t, z), sg(y)), x)),
             m(m(m(t, sg(z)), sg(y)), x), m(m(m(z, t), sg(x)), y), m(m(m(t, z), sg(x)), y),
             neg(m(m(m(t, sg(z)), sg(x)), y)))
    T2 = add(m(m(m(z, x), sg(y)), t), m(m(m(x, z), sg(y)), t), neg(m(m(m(x, sg(z)), sg(y)), t)),
             m(m(t, sg(y)), m(z, x)), m(m(t, sg(y)), m(x, z)), neg(m(m(t, sg(y)), m(x, sg(z)))),
             neg(m(m(t, m(sg(x), sg(z))), y)), neg(m(m(t, m(sg(z), sg(x))), y)),
             m(m(t, m(z, sg(x))), y), neg(m(m(x, m(sg(y), z)), t)), neg(m(m(x, m(z, sg(y))), t)),
             m(m(x, m(sg(z), sg(y))), t), neg(m(m(t, m(sg(y), z)), x)),
             neg(m(m(t, m(z, sg(y))), x)), m(m(t, m(sg(z), sg(y))), x),
             m(m(t, sg(x)), m(sg(z), y)), m(m(t, sg(x)), m(y, sg(z))), neg(m(m(t, sg(x)), m(y, z))))
    return [sp.expand(T1[k] - T2[k]) for k in N4]


def e(i):
    return [sp.Integer(1) if k == i else sp.Integer(0) for k in N4]


def new_table(c, M):
    M = sp.Matrix(M)
    Ninv = M.inv()
    rows = [list(M.row(i)) for i in N4]
    cn = [[[None] * 4 for _ in N4] for _ in N4]
    for i in N4:
        for j in N4:
            q = sp.Matrix([mul(c, rows[i], rows[j])]) * Ninv
            for k in N4:
                cn[i][j][k] = sp.simplify(q[k])
    return cn


def lean_expr(x):
    x = sp.sympify(x)
    if x.is_rational_function():
        x = sp.factor(sp.together(sp.expand(x)))
    s = sp.sstr(x).replace('**', '^')
    if '^(-' in s:
        n, d = sp.fraction(sp.together(x))
        s = '(' + sp.sstr(n).replace('**', '^') + ')/(' + sp.sstr(d).replace('**', '^') + ')'
    return '(' + s + ')'


def lean_mat(M):
    M = sp.Matrix(M)
    return '!![' + '; '.join(', '.join(lean_expr(M[i, j]) for j in N4) for i in N4) + ']'


def T_defs(names):
    """Lean definitions `Paper.X_T`, `Paper.X_T_eq` for rows X of Theorem 7 (for `tab_eq`)."""
    out = ['namespace Structurable.Paper', '']
    for n in names:
        c, _ = spec_table(n)
        body = '![' + ', '.join('![' + ', '.join('![' + ', '.join(sp.sstr(c[i][j][k]) for k in N4) + ']'
                                                for j in N4) + ']' for i in N4) + ']'
        out.append(f'def {n}_T : Fin 4 → Fin 4 → Fin 4 → ℚ := {body}')
        out.append(f'theorem {n}_T_eq : ∀ i j k, {n}.table.c i j k = {n}_T i j k := by decide +kernel')
        out.append('')
    out.append('end Structurable.Paper')
    return '\n'.join(out) + '\n'


def spec_table(name):
    """Structure constants of a row of Theorem 7 from Section2Data.lean (Spec ⟨h, D, prods⟩)."""
    src = open(os.path.join(ROOT, 'Structurable', 'Section2Data.lean'), encoding='utf-8').read()
    m = re.search(r'def ' + name + r' : Spec := ⟨(\d+), (\d+), \[(.*?)\]⟩', src, re.S)
    h, D, body = int(m.group(1)), int(m.group(2)), m.group(3)
    c = [[[sp.Integer(0)] * 4 for _ in N4] for _ in N4]
    for i in N4:
        for j in N4:
            for k in N4:
                if i == 0:
                    c[i][j][k] = sp.Integer(1 if j == k else 0)
                elif j == 0:
                    c[i][j][k] = sp.Integer(1 if i == k else 0)
    for t in re.findall(r'\((\d+),\s*(\d+),\s*(\d+),\s*(-?\d+)\)', body):
        i, j, k, a = int(t[0]) - 1, int(t[1]) - 1, int(t[2]) - 1, int(t[3])
        if i > 0 and j > 0:
            c[i][j][k] += sp.Rational(a, D)
    s = [1 if i < h else -1 for i in N4]
    return c, s


class Gen:
    """Accumulates Lean source and checks every emitted fact in sympy."""

    def __init__(self, simp_tables):
        self.out = []
        self.simp_tables = simp_tables

    def w(self, s=''):
        self.out.append(s)

    def iso(self, name, binders, src_lean, src_c, src_s, tgt_lean, tgt_c, tgt_s, M, hyps='',
            final_spec=None, Ninv=None, subs=None, close=None):
        """`noncomputable def name : IsoInv (sig src) (sig tgt)` via the rows of M (checked)."""
        M = sp.Matrix(M)
        if Ninv is None:
            Ninv = sp.simplify(M.inv())
        Ninv = sp.Matrix(Ninv)
        chk = (lambda x: sp.simplify(x)) if subs is None else (lambda x: sp.simplify(sp.sympify(x).subs(subs)))
        assert all(chk(v) == 0 for v in (M * Ninv - sp.eye(4))), (name, 'MN')
        rows = [list(M.row(i)) for i in N4]
        for i in N4:
            for j in N4:
                p = mul(src_c, rows[i], rows[j])
                q = [sum(tgt_c[i][j][k] * rows[k][m] for k in N4) for m in N4]
                for m in N4:
                    assert chk(p[m] - q[m]) == 0, (name, i, j, m, p[m], q[m])
            for m in N4:
                assert chk(src_s[m] * rows[i][m] - tgt_s[i] * rows[i][m]) == 0, (name, 'sig', i)
        T = self.simp_tables
        CL = '(try field_simp) <;> (try ring_nf) <;> (try simp) <;> (try assumption)' if close is None else close
        if final_spec is not None:
            T = T + f', Paper.{final_spec}_T, Paper.{final_spec}'
        body = [
            f'  isoOfVecs {lean_mat(M)}',
            f'    {lean_mat(Ninv)}',
            '    (by ext i j; fin_cases i <;> fin_cases j <;>',
            f'      simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four] <;> {CL})',
            '    (by intro i j; fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;>',
            "      simp only [coord_mul', coord_add, coord_smul, coord_asT, Fin.sum_univ_four] <;>",
            f'      simp [{T}] <;> {CL})',
            '    (by intro i; fin_cases i <;> ext k <;> fin_cases k <;>',
            f'      simp only [coord_sig, coord_smul, coord_asT] <;> simp [{T}])']
        if final_spec is None:
            self.w(f'noncomputable def {name} {binders} {hyps}:')
            self.w(f'    IsoInv (sig ({src_lean})) (sig ({tgt_lean})) :=')
            for b in body:
                self.w(b)
        else:
            self.w(f'theorem {name} {binders} {hyps}:')
            self.w(f'    Nonempty (IsoInv (sig ({src_lean})) (sig (Paper.{final_spec}.tableK K))) := by')
            self.w(f'  rw [tab_eq Paper.{final_spec} Paper.{final_spec}_T Paper.{final_spec}_T_eq]')
            self.w('  exact ⟨' + body[0].strip())
            for b in body[1:]:
                self.w(b)
            self.out[-1] += '⟩'
        self.w()

    def iso_final(self, name, binders, src_lean, src_c, src_s, tl, tc, ts, M, hyps='',
                  simp_extra='', **kw):
        """Like `iso` with `final_spec`, for `tl = 'spec:Xnn'` (a row of Theorem 7) or a Lean
        table `tl` (unfolded by `simp_extra`)."""
        if tl.startswith('spec:'):
            return self.iso(name, binders, src_lean, src_c, src_s, None, tc, ts, M, hyps=hyps,
                            final_spec=tl[5:], **kw)
        saved = self.simp_tables
        self.simp_tables = saved + ', ' + simp_extra
        n0 = len(self.out)
        self.iso(name, binders, src_lean, src_c, src_s, tl, tc, ts, M, hyps=hyps, **kw)
        self.simp_tables = saved
        # turn the `def` into a `Nonempty` theorem
        body = self.out[n0 + 2:]
        while body and body[-1] == '':
            body.pop()
        self.out[n0:] = [f'theorem {name} {binders} {hyps}:',
                         f'    Nonempty (IsoInv (sig ({src_lean})) (sig ({tl}))) :=',
                         '  ⟨' + body[0].strip()] + body[1:]
        self.out[-1] += '⟩'
        self.w()

    def fact(self, name, binders, tab_lean, c, s, ijkl, m, hyps=''):
        """`lemma name (h : ID ≡ 0) : poly = 0` for coordinate m of ID(e_i,e_j,e_k,e_l)."""
        i, j, k, l = ijkl
        poly = ID(c, s, e(i), e(j), e(k), e(l))[m]
        T = self.simp_tables
        self.w(f'lemma {name} {binders} {hyps}')
        self.w(f'    (h : ∀ x y z w : TAlg ({tab_lean}), ID (sig ({tab_lean})) x y z w = 0) :')
        self.w(f'    ({lean_expr(poly)} : K) = 0 := by')
        self.w(f'  have E : coord (ID (sig ({tab_lean})) (e {i}) (e {j}) (e {k}) (e {l})) {m} = ({lean_expr(poly)} : K) := by')
        self.w('    simp only [ID, coord_add, coord_sub, coord_mul, coord_mul\', coord_sig, coord_e, Fin.sum_univ_four]')
        self.w(f'    simp [{T}] <;> ring')
        self.w('  rw [h, coord_zero] at E')
        self.w('  exact E.symm')
        self.w()
        return sp.factor(poly)
