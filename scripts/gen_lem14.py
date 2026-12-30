"""Generator of Lemma 14 (`cubic`), the classification part: every traceless commutative
multiplication on a 2-dim space over an algebraically closed field of char 0 is, up to GL(V),
one of K₀, K₁, K₂, K₃.  Writes Structurable/Section2Lem14.lean.

`K.conjM g h` (h = g⁻¹) is `K^g(x, y) = g K(hx, hy)`.  A basis change with new basis vectors
v₁, v₂ (old coordinates) is h = [v₁ v₂] (columns), g = h⁻¹.  The matrices are those of case 1
of the proof of Theorem 15 (gen_thm15.py), checked here again in the language of `CMul`."""
import sympy as sp, os

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
g1, g2, g3, b3, t, d, s = sp.symbols('g1 g2 g3 b3 t δ s')


def mulK(P, x, y):
    G1, G2, G3, B3 = P
    k22, k23, k33 = (-G2, G1), (-G3, G2), (B3, G3)
    return tuple(sp.expand(x[0] * y[0] * k22[i] + (x[0] * y[1] + x[1] * y[0]) * k23[i] + x[1] * y[1] * k33[i])
                 for i in range(2))


def conj(P, g, h):
    lin = lambda m, x: (m[0, 0] * x[0] + m[0, 1] * x[1], m[1, 0] * x[0] + m[1, 1] * x[1])
    e2, e3 = (1, 0), (0, 1)
    return [lin(g, mulK(P, lin(h, a), lin(h, b))) for (a, b) in [(e2, e2), (e2, e3), (e3, e3)]]


def ofp(P):
    G1, G2, G3, B3 = P
    return [(-G2, G1), (-G3, G2), (B3, G3)]


def check(P, rows, target, subs=None):
    h = sp.Matrix(rows).T
    g = h.inv()
    c = conj(P, g, h)
    o = ofp(target)
    f = (lambda x: sp.simplify(x)) if subs is None else (lambda x: sp.simplify(sp.sympify(x).subs(subs)))
    for u, v in zip(c, o):
        for a, b in zip(u, v):
            assert f(a - b) == 0, (P, rows, target, a, b)
    return g, h


def lm(M):
    M = sp.Matrix(M)
    return '!![' + '; '.join(', '.join('(' + sp.sstr(sp.factor(M[i, j])).replace('**', '^') + ')'
                                       for j in range(2)) for i in range(2)) + ']'


out = []
w = out.append
K0, K1, K2, K3 = (0, 0, 0, 0), (1, 0, 0, 0), (0, -1, 0, 0), (1, 0, 0, 1)
TAC_GH = ('by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> '
          '(try field_simp) <;> (try ring_nf) <;> (try simp)')
TAC_K = ('by simp only [conjM, conj, lin, mul, ofParams, Matrix.of_apply, Matrix.cons_val\', '
         'Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val\', '
         'Matrix.cons_val_fin_one, Matrix.head_fin_const, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, CMul.mk.injEq, '
         'Prod.mk.injEq]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (try field_simp) <;> (try ring_nf) <;> (try simp)')


def case(name, P, rows, target, hyps, binders, subs=None, gh=None, close=None):
    g, h = check(P, rows, target, subs)
    if gh is not None:
        g, h = gh
    tk = TAC_K if close is None else TAC_K.replace('(try field_simp) <;> (try ring_nf) <;> (try simp)', close)
    tg = TAC_GH if close is None else TAC_GH.replace('(try field_simp) <;> (try ring_nf) <;> (try simp)', close)
    G1, G2, G3, B3 = [(lambda f: '(' + sp.sstr(f[0]).replace('**', '^') + ') / (' + sp.sstr(f[1]).replace('**', '^') + ')' if f[1] != 1 else sp.sstr(f[0]).replace('**', '^'))(sp.fraction(sp.together(x))) for x in P]
    T = [sp.sstr(x).replace('**', '^') for x in target]
    w(f'theorem {name} {binders} {hyps} :')
    w(f'    (ofParams ({G1}) ({G2}) ({G3}) ({B3})).conjM {lm(g)} {lm(h)} = ofParams ({T[0]}) ({T[1]}) ({T[2]}) ({T[3]}) ∧')
    w(f'    ({lm(g)} : Matrix (Fin 2) (Fin 2) F) * {lm(h)} = 1 :=')
    w(f'  ⟨{tk},')
    w(f'   {tg}⟩')
    w('')


# --- b3 = 0 --------------------------------------------------------------------------------------
case('n_K1', (g1, 0, 0, 0), [[1, 0], [0, g1]], K1, '(hg : g1 ≠ 0)', '{g1 : F}')
u = -1 / (3 * g2 ** 2)
case('n_K2a', (g1, g2, 0, 0), [[3 * g2 * u, -g1 * u], [0, 1]], K2, '(hg : g2 ≠ 0)', '{g1 g2 : F}')
# table b2 = -g3 (CMul)
b2 = -g3
case('n_K2b', (-3 * g2 ** 2 / (4 * b2), g2, g3, 0), [[0, -1 / b2], [1, g2 / (2 * b2)]], K2,
     '(hb : g3 ≠ 0)', '{g2 g3 : F}')
uu = -1 / d
spl, smi = (3 * g2 + d) / (6 * b2), (3 * g2 - d) / (6 * b2)
K3p = (0, sp.Rational(1, 3), sp.Rational(-1, 3), 0)
case('n_K3p', ((d ** 2 - 9 * g2 ** 2) / (12 * b2), g2, g3, 0), [[uu, uu * spl], [-uu, -uu * smi]], K3p,
     '(hb : g3 ≠ 0) (hd : δ ≠ 0)', '{g2 g3 δ : F}')
# K₃' → K₃ with s² = -3: rows ((s-3)/2, s), (-(3+s)/2, -s); h = rows^T, g = h⁻¹ reduced mod s² + 3
hS = sp.Matrix([[(s - 3) / 2, s], [-(3 + s) / 2, -s]]).T
gS = sp.Matrix([[sp.Rational(-1, 3), sp.Rational(-1, 3)], [(1 - s) / 6, (1 + s) / 6]]).T
assert all(sp.simplify(x.subs(s, sp.sqrt(-3))) == 0 for x in (gS * hS - sp.eye(2)))
SCL = '(try ring_nf) <;> (try simp only [hs]) <;> (try ring_nf)'
case('n_K3', K3p, [[(s - 3) / 2, s], [-(3 + s) / 2, -s]], K3, '(hs : s ^ 2 = -3)', '{s : F}',
     subs={s: sp.sqrt(-3)}, gh=(gS, hS), close=SCL)
# b3 ≠ 0: swap (g1 = 0) and root
case('n_swap', (0, g2, g3, b3), [[0, 1], [1, 0]], (b3, -g3, -g2, 0), '', '{g2 g3 b3 : F}')
case('n_root', (g1, g2, g3, g1 * t ** 3 + 3 * g2 * t ** 2 + 3 * g3 * t), [[1, 0], [t, 1]],
     (g1, g1 * t + g2, g3 + g1 * t ** 2 + 2 * g2 * t, 0), '', '{g1 g2 g3 t : F}')

body = '\n'.join(out)
L = lambda x: sp.sstr(x).replace('**', '^')
E2 = -3 * g2 ** 2 / (4 * b2)
E3 = (d ** 2 - 9 * g2 ** 2) / (12 * b2)
n2, d2 = sp.fraction(sp.together(E2))
n3, d3 = sp.fraction(sp.together(E3))
k2 = sp.cancel((g1 * d2 - n2) / (9 * g2 ** 2 - 12 * g3 * g1))
k3 = sp.cancel((g1 * d3 - n3) / (9 * g2 ** 2 - 12 * g3 * g1 - d ** 2))
assert k2.is_number and k3.is_number, (k2, k3)
RB3 = L(sp.factor(g1 * t ** 3 + 3 * g2 * t ** 2 + 3 * g3 * t))
RG2 = L(g1 * t + g2)
RG3 = L(g3 + g1 * t ** 2 + 2 * g2 * t)

lean = f'''import Structurable.Section2Cubic
import Mathlib.FieldTheory.IsAlgClosed.Basic

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-!
# Lemma 14 (`cubic`): the four classes (generated by `scripts/gen_lem14.py`)

Over an algebraically closed field of characteristic `0` (the paper: `ℂ`), every traceless
commutative multiplication `K` on `V = ⟨e₂, e₃⟩` is, up to the action of `GL(V)`, one of
`K₀ = 0`, `K₁ : e₂e₂ = e₃`, `K₂ : e₂e₂ = e₂, e₂e₃ = e₃e₂ = -e₃`, `K₃ : e₂e₂ = e₃, e₃e₃ = e₂`.

The paper reduces this to the four classes of binary cubic forms; here the changes of basis
are explicit (the same as in the proof of Theorem 15, `Section2Thm15.lean`): first `e₃` is made
a root of `c_K` (a root of a cubic polynomial), then the remaining quadratic factor is split.
-/

namespace Structurable.Cubic.CMul

variable {{F : Type*}} [Field F] [CharZero F]

/-- `K^g(x, y) = g K(hx, hy)` for matrices `g`, `h` (`h = g⁻¹`). -/
def conjM (K : CMul F) (g h : Matrix (Fin 2) (Fin 2) F) : CMul F :=
  K.conj (g 0 0) (g 0 1) (g 1 0) (g 1 1) (h 0 0) (h 0 1) (h 1 0) (h 1 1)

/-- The action is compatible with products. -/
theorem conjM_conjM (K : CMul F) (g h g' h' : Matrix (Fin 2) (Fin 2) F) :
    (K.conjM g h).conjM g' h' = K.conjM (g' * g) (h * h') := by
  obtain ⟨⟨p1, p2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩⟩ := K
  simp only [conjM, conj, lin, mul, Matrix.mul_apply, Fin.sum_univ_two, Prod.smul_mk,
    Prod.mk_add_mk, smul_eq_mul, CMul.mk.injEq, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

theorem assoc4 (a b c d : Matrix (Fin 2) (Fin 2) F) : a * b * (c * d) = a * (b * c) * d := by
  simp only [Matrix.mul_assoc]

{body}
/-- Lemma 14 when `e₃` is a root of `c_K` (`b₃ = 0`). -/
theorem lem14_b3 [IsAlgClosed F] (g1 g2 g3 : F) :
    ∃ g h : Matrix (Fin 2) (Fin 2) F, g * h = 1 ∧
      ((ofParams g1 g2 g3 0).conjM g h = ofParams 0 0 0 0 ∨
        (ofParams g1 g2 g3 0).conjM g h = ofParams 1 0 0 0 ∨
        (ofParams g1 g2 g3 0).conjM g h = ofParams 0 (-1) 0 0 ∨
        (ofParams g1 g2 g3 0).conjM g h = ofParams 1 0 0 1) := by
  by_cases hb : g3 = 0
  · subst hb
    by_cases hg2 : g2 = 0
    · subst hg2
      by_cases hg1 : g1 = 0
      · subst hg1
        refine ⟨1, 1, by simp, Or.inl ?_⟩
        simp [conjM, conj, lin, mul, ofParams]
      · obtain ⟨e1, e2⟩ := n_K1 hg1
        exact ⟨_, _, e2, Or.inr (Or.inl e1)⟩
    · obtain ⟨e1, e2⟩ := n_K2a (g1 := g1) hg2
      exact ⟨_, _, e2, Or.inr (Or.inr (Or.inl e1))⟩
  · by_cases hD : 9 * g2 ^ 2 - 12 * g3 * g1 = 0
    · have e0 : g1 = ({L(n2)}) / ({L(d2)}) := by
        rw [eq_div_iff (by simpa using hb)]; linear_combination ({L(k2)} : F) * hD
      subst e0
      obtain ⟨e1, e2⟩ := n_K2b hb (g2 := g2)
      exact ⟨_, _, e2, Or.inr (Or.inr (Or.inl e1))⟩
    · obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_eq_mul_self (9 * g2 ^ 2 - 12 * g3 * g1)
      have hd : δ ≠ 0 := by rintro rfl; apply hD; linear_combination hδ
      have e0 : g1 = ({L(n3)}) / ({L(d3)}) := by
        rw [eq_div_iff (by simpa using hb)]; linear_combination ({L(k3)} : F) * hδ
      subst e0
      obtain ⟨e1, e2⟩ := n_K3p hb hd (g2 := g2)
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (-3 : F)
      obtain ⟨f1, f2⟩ := n_K3 (s := s) (by rw [sq]; exact hs.symm)
      rw [← e1, conjM_conjM] at f1
      refine ⟨_, _, ?_, Or.inr (Or.inr (Or.inr f1))⟩
      rw [assoc4, e2, Matrix.mul_one, f2]

/-- **Lemma 14 (`cubic`).** Over an algebraically closed field of characteristic `0`, every
traceless commutative multiplication `K` on `F²` is, up to `GL₂(F)`, one of `K₀, K₁, K₂, K₃`. -/
theorem lem14 [IsAlgClosed F] (K : CMul F) (hK : K.Traceless) :
    ∃ g h : Matrix (Fin 2) (Fin 2) F, g * h = 1 ∧
      (K.conjM g h = ofParams 0 0 0 0 ∨ K.conjM g h = ofParams 1 0 0 0 ∨
        K.conjM g h = ofParams 0 (-1) 0 0 ∨ K.conjM g h = ofParams 1 0 0 1) := by
  obtain ⟨g1, g2, g3, b3, rfl⟩ := (traceless_iff K).1 hK
  by_cases hb : b3 = 0
  · subst hb; exact lem14_b3 g1 g2 g3
  · by_cases hg : g1 = 0
    · subst hg
      obtain ⟨e1, e2⟩ := n_swap (g2 := g2) (g3 := g3) (b3 := b3)
      obtain ⟨g, h, hgh, hK⟩ := lem14_b3 b3 (-g3) (-g2)
      rw [← e1, conjM_conjM] at hK
      refine ⟨_, _, ?_, hK⟩
      rw [assoc4, e2, Matrix.mul_one, hgh]
    · obtain ⟨t, ht⟩ : ∃ t : F, g1 * t ^ 3 + 3 * g2 * t ^ 2 + 3 * g3 * t + -b3 = 0 := by
        obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
          (Polynomial.C g1 * Polynomial.X ^ 3 + Polynomial.C (3 * g2) * Polynomial.X ^ 2 +
            Polynomial.C (3 * g3) * Polynomial.X + Polynomial.C (-b3))
          (by rw [Polynomial.degree_cubic hg]; norm_num)
        exact ⟨t, by simpa [Polynomial.IsRoot] using ht⟩
      have e0 : b3 = {RB3} := by linear_combination -ht
      subst e0
      obtain ⟨e1, e2⟩ := n_root (g1 := g1) (g2 := g2) (g3 := g3) (t := t)
      obtain ⟨g, h, hgh, hK⟩ := lem14_b3 g1 ({RG2}) ({RG3})
      rw [← e1, conjM_conjM] at hK
      refine ⟨_, _, ?_, hK⟩
      rw [assoc4, e2, Matrix.mul_one, hgh]

end Structurable.Cubic.CMul
'''
open(os.path.join(ROOT, 'Structurable', 'Section2Lem14.lean'), 'w', encoding='utf-8').write(lean)
print('ok')
