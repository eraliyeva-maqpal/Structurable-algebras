"""Generates Structurable/Section2Th22.lean and Structurable/Section2Th31.lean:
one Lean lemma per ID value printed in the proofs of Theorems 12 and 15.
Formulas are transcribed from the .tex (lines 594-698 and 732-908).
Paper indices e1..e4 become Lean `e 0`..`e 3`."""
import sys, os

root = sys.argv[1]

def lemma(name, doc, table, quad, vec, extra_simp=""):
    q = " ".join("(e %d)" % (i - 1) for i in quad)
    return f'''/-- {doc} -/
lemma {name} : ID (sig ({table})) {q}
    = (v4 ({vec[0]}) ({vec[1]}) ({vec[2]}) ({vec[3]}) : TAlg ({table})) := by
  ext k
  simp only [ID, coord_add, coord_sub, coord_smul, coord_mul, coord_sig, coord_e, coord_v4,
    Fin.sum_univ_four]
  fin_cases k <;> simp [TABLEDEFS{extra_simp}] <;> ring

'''

# ------------------------------------------------------------------ Theorem 12
def T22(a="a", p3="p3", q3="q3", l33="l33", l43="l43", p4="p4", q4="q4", l34="l34", l44="l44",
        u1="u1", u2="u2", v1="v1", v2="v2", w1="w1", w2="w2", r3="r3", r4="r4"):
    args = [a, p3, q3, l33, l43, p4, q4, l34, l44, u1, u2, v1, v2, w1, w2, r3, r4]
    return "T22 ⟨" + ", ".join(args) + "⟩"

c1 = dict(a="1", l33="1", l43="0", l34="0", l44="1")
c1p = dict(c1, p3="0", q3="0", p4="0", q4="0")
c1u = dict(c1p, u1="u", u2="u", v1="v", v2="v", w1="w", w2="w")
c2 = dict(a="1", l33="1", l43="0", l34="0", l44="-1")
c2p = dict(c2, p3="0", q3="0", p4="0", q4="0")
c3 = dict(a="0", l33="0", l43="0", l34="0", l44="0")
c3p = dict(c3, p3="0", p4="0")
c4 = dict(a="0", l33="0", l43="0", l34="1", l44="0")

th22 = [
 ("gen_3122", "General table.", {}, (3,1,2,2), ["0","0","-2*(a - l33^2 - l34*l43)","2*l43*(l33+l44)"]),
 ("gen_4122", "General table.", {}, (4,1,2,2), ["0","0","2*l34*(l33+l44)","-2*(a - l34*l43 - l44^2)"]),
 ("c1_2133", "Case 1 (`a = 1`, `L = Id`).", c1, (2,1,3,3), ["0","0","2*(p3+q3)","0"]),
 ("c1_1232", "Case 1.", c1, (1,2,3,2), ["2*(3*p3-q3)","-2*(p3-3*q3)","0","0"]),
 ("c1_2144", "Case 1.", c1, (2,1,4,4), ["0","0","0","2*(p4+q4)"]),
 ("c1_1242", "Case 1.", c1, (1,2,4,2), ["2*(3*p4-q4)","-2*(p4-3*q4)","0","0"]),
 ("c1_3231", "Case 1, after `p₃ = q₃ = p₄ = q₄ = 0`.", c1p, (3,2,3,1), ["6*(u1-u2)","-6*(u1-u2)","0","0"]),
 ("c1_4241", "Case 1, after `p = q = 0`.", c1p, (4,2,4,1), ["6*(v1-v2)","-6*(v1-v2)","0","0"]),
 ("c1_3124", "Case 1, after `p = q = 0`.", c1p, (3,1,2,4), ["-4*(w1-w2)","4*(w1-w2)","0","0"]),
 ("c1_1343", "Case 1, after `u₁ = u₂ = u`, `v₁ = v₂ = v`, `w₁ = w₂ = w`.", c1u, (1,3,4,3), ["0","0","6*(r3*r4+2*w)","6*(r4^2-2*u)"]),
 ("c1_1434", "Case 1, after `u₁ = u₂ = u`, `v₁ = v₂ = v`, `w₁ = w₂ = w`.", c1u, (1,4,3,4), ["0","0","6*(r3^2-2*v)","6*(r3*r4+2*w)"]),
 ("c2_2133", "Case 2 (`a = 1`, `L = diag(1,-1)`).", c2, (2,1,3,3), ["0","0","2*(p3+q3)","0"]),
 ("c2_1232", "Case 2.", c2, (1,2,3,2), ["2*(3*p3-q3)","-2*(p3-3*q3)","0","0"]),
 ("c2_2144", "Case 2.", c2, (2,1,4,4), ["0","0","0","2*(p4-q4)"]),
 ("c2_1422", "Case 2.", c2, (1,4,2,2), ["2*(3*p4+q4)","2*(p4+3*q4)","0","0"]),
 ("c2_3421", "Case 2.", c2, (3,4,2,1), ["0","0","4*(p4+q4)","2*(p3-q3-2*r4)"]),
 ("c2_4321", "Case 2.", c2, (4,3,2,1), ["0","0","2*(p4+q4-2*r3)","4*(p3-q3)"]),
 ("c2_1343", "Case 2, after `p = q = 0`.", c2p, (1,3,4,3), ["0","0","6*(r3*r4+w1+w2)","6*(r4^2-u1+u2)"]),
 ("c2_1434", "Case 2, after `p = q = 0`.", c2p, (1,4,3,4), ["0","0","6*(r3^2-v1-v2)","6*(r3*r4+w1-w2)"]),
 ("c3_1322", "Case 3 (`a = 0`, `L = 0`).", c3, (1,3,2,2), ["0","2*p3","0","0"]),
 ("c3_1422", "Case 3.", c3, (1,4,2,2), ["0","2*p4","0","0"]),
 ("c3_3231", "Case 3, after `p₃ = p₄ = 0`.", c3p, (3,2,3,1), ["0","6*(q3^2-u1)","0","0"]),
 ("c3_4241", "Case 3, after `p₃ = p₄ = 0`.", c3p, (4,2,4,1), ["0","6*(q4^2-v1)","0","0"]),
 ("c3_3124", "Case 3, after `p₃ = p₄ = 0`.", c3p, (3,1,2,4), ["0","-4*(q3*q4-w1)","0","0"]),
 ("c3_1343", "Case 3, after `p₃ = p₄ = 0`.", c3p, (1,3,4,3), ["0","0","6*(r3*r4+w1)","6*(r4^2-u1)"]),
 ("c3_1434", "Case 3, after `p₃ = p₄ = 0`.", c3p, (1,4,3,4), ["0","0","6*(r3^2-v1)","6*(r3*r4+w1)"]),
 ("c3_4441", "Case 3, after `p₃ = p₄ = 0`.", c3p, (4,4,4,1), ["0","8*q4*v2","0","0"]),
 ("c3_3431", "Case 3, after `p₃ = p₄ = 0`.", c3p, (3,4,3,1), ["8*(r3*u1+r4*w1)","8*(q3*w2+r3*u2+r4*w2)","-6*(r3*r4+w1)","-6*(r4^2-u1)"]),
 ("c3_4431", "Case 3, after `p₃ = p₄ = 0`.", c3p, (4,4,3,1), ["-2*(r3*w1+r4*v1)","2*(q3*v2+3*q4*w2-r3*w2-r4*v2)","0","0"]),
 ("c4_1322", "Case 4 (`a = 0`, `L = N`).", c4, (1,3,2,2), ["0","2*p3","0","0"]),
 ("c4_1242", "Case 4.", c4, (1,2,4,2), ["6*p3","-2*(p4-3*q3)","0","0"]),
 ("c4_3421", "Case 4.", c4, (3,4,2,1), ["0","0","2*(2*p4+q3+r4)","2*p3"]),
 ("c4_4321", "Case 4.", c4, (4,3,2,1), ["0","0","2*(p4+2*q3-r4)","4*p3"]),
 ("c4_4421", "Case 4.", c4, (4,4,2,1), ["0","0","2*(3*q4-r3)","2*(3*p4-r4)"]),
 ("c4_2144", "Case 4.", c4, (2,1,4,4), ["0","0","2*(q4+5*r3)","2*(p4+5*r4)"]),
 ("c4_3231", "Case 4.", c4, (3,2,3,1), ["6*p3*q3","6*(q3^2-u1)","0","0"]),
 ("c4_1343", "Case 4.", c4, (1,3,4,3), ["0","0","6*(r3*r4-u2+w1)","6*(r4^2-u1)"]),
 ("c4_1434", "Case 4.", c4, (1,4,3,4), ["0","0","6*(r3^2-v1+w2)","6*(r3*r4+w1)"]),
]

head22 = '''import Structurable.Section2

/-!
# Section 2, type `(2,2)`: the `ID` values in the proof of Theorem 12 (`Th22`)

The general table of a unital algebra with involution of type `(2,2)`
(`ℋ = ⟨e₁,e₂⟩`, `𝒮 = ⟨e₃,e₄⟩`), lines 583–592 of the `.tex`:
```
e₂e₂ = a e₁,
e₂e₃ = p₃e₁+q₃e₂+l₃₃e₃+l₄₃e₄,   e₃e₂ = -p₃e₁-q₃e₂+l₃₃e₃+l₄₃e₄,
e₂e₄ = p₄e₁+q₄e₂+l₃₄e₃+l₄₄e₄,   e₄e₂ = -p₄e₁-q₄e₂+l₃₄e₃+l₄₄e₄,
e₃e₃ = u₁e₁+u₂e₂,   e₄e₄ = v₁e₁+v₂e₂,
e₃e₄ = w₁e₁+w₂e₂+r₃e₃+r₄e₄,   e₄e₃ = w₁e₁+w₂e₂-r₃e₃-r₄e₄.
```
Each lemma is one line of the proof of Theorem 12: the value of `ID` on basis vectors, as a
polynomial identity in the remaining parameters, for the specialisation of the table used
at that point of the proof (the case and the equalities already derived there).
Generated by `scripts/gen_id_lean.py`. `v4 c₁ c₂ c₃ c₄ = c₁e₁+c₂e₂+c₃e₃+c₄e₄`.
-/

namespace Structurable.Th22

open TAlg

variable {K : Type*} [Field K]

/-- The 17 parameters of the general `(2,2)` table. -/
structure P22 (K : Type*) where
  a : K
  p3 : K
  q3 : K
  l33 : K
  l43 : K
  p4 : K
  q4 : K
  l34 : K
  l44 : K
  u1 : K
  u2 : K
  v1 : K
  v2 : K
  w1 : K
  w2 : K
  r3 : K
  r4 : K

/-- Products `eᵢeⱼ` of the general `(2,2)` table. -/
def prod22 (P : P22 K) : Fin 4 → Fin 4 → Fin 4 → K :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![P.a, 0, 0, 0], ![P.p3, P.q3, P.l33, P.l43], ![P.p4, P.q4, P.l34, P.l44]],
    ![![0, 0, 1, 0], ![-P.p3, -P.q3, P.l33, P.l43], ![P.u1, P.u2, 0, 0],
      ![P.w1, P.w2, P.r3, P.r4]],
    ![![0, 0, 0, 1], ![-P.p4, -P.q4, P.l34, P.l44], ![P.w1, P.w2, -P.r3, -P.r4],
      ![P.v1, P.v2, 0, 0]]]

/-- The general `(2,2)` table: `ē₃ = -e₃`, `ē₄ = -e₄`. -/
def T22 (P : P22 K) : Table K 4 := ⟨prod22 P, ![1, 1, -1, -1]⟩

/-- The vector `c₁e₁ + c₂e₂ + c₃e₃ + c₄e₄`. -/
def v4 {t : Table K 4} (c1 c2 c3 c4 : K) : TAlg t := ![c1, c2, c3, c4]

omit [Field K] in
lemma coord_v4 [Field K] {t : Table K 4} (c1 c2 c3 c4 : K) (i : Fin 4) :
    coord (v4 c1 c2 c3 c4 : TAlg t) i = ![c1, c2, c3, c4] i := rfl

variable (a p3 q3 l33 l43 p4 q4 l34 l44 u1 u2 v1 v2 w1 w2 r3 r4 u v w : K)

set_option maxHeartbeats 2000000

'''

# ------------------------------------------------------------------ Theorem 15
def T31(**o):
    names = ["a1","a2","a3","a4","a5","a6","b1","b2","b3","b4","b5","b6","g1","g2","g3","g4","g5","g6","lam"]
    return "T31 ⟨" + ", ".join(o.get(n, n) for n in names) + "⟩"

k1 = dict(lam="1", b6="0", g6="0", a4="0", a5="0", a1="g4", a3="-b5")
K1 = dict(k1, g1="1", b1="0", b2="0", b3="0", g2="0", g3="0")
K2 = dict(k1, b1="1", g2="-1", b2="0", b3="0", g1="0", g3="0")
K2r = dict(K2, b4="0", b5="0", g5="0", a2="0", a6="0")
K3 = dict(k1, g1="1", b3="1", b1="0", b2="0", g2="0", g3="0")
K0 = dict(k1, b1="0", b2="0", b3="0", g1="0", g2="0", g3="0")
L0 = dict(lam="0", a1="0", a3="0", a4="0", a5="0")
L0a = dict(L0, a2="0")
Ciii = dict(L0a, b4="1", g4="0", b5="0", g5="-1", b1="0", g1="p", b2="0", g2="0", b3="q", g3="0",
            a6="1", b6="0", g6="0")
Cd = dict(L0a, b4="0", g4="0", b5="1", g5="0", b1="0", g1="0", b2="r", g2="0", b3="q", g3="-r",
          a6="0", b6="d", g6="0")

th31 = [
 ("c1a_1422", "Case 1(a): `λ = 1`, Lemma 13, `K = K₁`.", K1, (1,4,2,2), ["2*g4*(a2+b4)","2*b5","2*(b4+g5)","0"]),
 ("c1a_2222", "Case 1(a).", K1, (2,2,2,2), ["3*b5","3*a2-5*b4","-8*g4","0"]),
 ("c1a_4321", "Case 1(a).", K1, (4,3,2,1), ["-2*(a2*b4+a6-b5*g4)","0","0","2*(a2-g5)"]),
 ("c1b_1422", "Case 1(b): `K = K₂`.", K2, (1,4,2,2), ["2*g4*(a2+b4)","4*b4","0","0"]),
 ("c1b_1433", "Case 1(b).", K2, (1,4,3,3), ["2*b5*(a2-g5)","0","-2*b5","0"]),
 ("c1b_4231", "Case 1(b).", K2, (4,2,3,1), ["-2*(a2*g5-a6+b5*g4)","0","4*g5","2*(a2+b4)"]),
 ("c1b_2232", "Case 1(b), after `β₄ = β₅ = γ₅ = α₂ = α₆ = 0`.", K2r, (2,2,3,2), ["0","0","2*(4*g4-3)","0"]),
 ("c1c_1234", "Case 1(c): `K = K₃`.", K3, (1,2,3,4), ["2*(a2*b4-a2*g5+2*a6-2*b5*g4)","2*g4","-2*b5","0"]),
 ("c1c_1422", "Case 1(c).", K3, (1,4,2,2), ["2*g4*(a2+b4)","2*b5","2*(b4+g5)","0"]),
 ("c1c_2233", "Case 1(c).", K3, (2,2,3,3), ["2*(a2*g5-a6+b5*g4)","0","2*b5","2*(a2-g5)"]),
 ("c1c_2222", "Case 1(c).", K3, (2,2,2,2), ["3*b5","3*a2-5*b4-3","-8*g4","0"]),
 ("c1d_3232", "Case 1(d): `K = K₀`.", K0, (3,2,3,2), ["2*a2*(b4+g5)","0","0","-2*(b4+g5)"]),
 ("c1d_2233", "Case 1(d).", K0, (2,2,3,3), ["2*(a2*g5-a6+b5*g4)","0","0","2*(a2-g5)"]),
 ("c2_4231", "Case 2: `λ = 0`, Lemma 13.", L0, (4,2,3,1), ["-2*a2*g5","-2*(b1*b5+b2*b4+b2*g5+b5*g2)","-2*(b2*g4+b5*g1+2*g2*g5)","2*a2"]),
 ("c2ciii_2223", "Case 2(c)(iii): `Ψ = diag(1,-1)`, `e₂e₂ = pe₃`, `e₃e₃ = qe₂`, `z₀ = 0`, `α₆ = 1`.", Ciii, (2,2,2,3), ["0","0","3*p^2*q","0"]),
 ("c2ciii_2333", "Case 2(c)(iii).", Ciii, (2,3,3,3), ["0","3*p*q^2","0","0"]),
 ("c2d_3323", "Case 2(d): `Ψ(e₂) = 0`, `Ψ(e₃) = e₂`, `e₂e₃ = re₂`, `e₃e₃ = qe₂-re₃`, `z₀ = de₂`, `α₆ = 0`.", Cd, (3,3,2,3), ["0","6*r^3","0","0"]),
]

head31 = '''import Structurable.Section2Lem31
import Structurable.Section2Th22

/-!
# Section 2, type `(3,1)`: the `ID` values in the proof of Theorem 15 (`Th31`)

The general `(3,1)` table `T31` is the one of Lemma 13 (`Section2Lem31.lean`).
Each lemma is one line of the proof of Theorem 15, for the specialisation of the table
used at that point (case, normal form of `K` or `Ψ`, equalities already derived).
The three identities `(R1)–(R3)` are proved for arbitrary `x, y ∈ ℋ₀`, and the four values
in Case 2(e) are proved with the associator written out.
Generated by `scripts/gen_id_lean.py`.
-/

namespace Structurable.Th31

open TAlg Th22

variable {K : Type*} [Field K]

variable (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 g1 g2 g3 g4 g5 g6 lam p q r d x2 x3 y2 y3 : K)

set_option maxHeartbeats 2000000

'''

tail31 = '''/-! ### Case 2 (`λ = 0`, `α₂ = 0`): the identities giving (R1)–(R3), for all `x, y ∈ ℋ₀` -/

section R123

/-- The algebra of Case 2 (`λ = 0`, Lemma 13, `α₂ = 0`). -/
abbrev T2 : Table K 4 := TABLE_L0A

/-- `Ψ(h) = h e₄`; (R1): `ID(e₁,e₄,x,y) = 2(Ψ(xy) + Ψ(x)y)`. -/
lemma c2_R1 : ID (sig (T2 a6 b1 b2 b3 b4 b5 b6 g1 g2 g3 g4 g5 g6)) (e 0) (e 3)
      (v4 0 x2 x3 0) (v4 0 y2 y3 0)
    = (2 : K) • ((v4 0 x2 x3 0 * v4 0 y2 y3 0) * e 3 + (v4 0 x2 x3 0 * e 3) * v4 0 y2 y3 0) := by
  ext k
  simp only [ID, coord_add, coord_sub, coord_smul, coord_mul, coord_sig, coord_e, coord_v4,
    Fin.sum_univ_four]
  fin_cases k <;> simp [T31, prod31] <;> ring

/-- (R2): `ID(e₁,x,e₄,e₄) = -6(xz - Ψ²(x))`, `z = e₄e₄ = α₆e₁ + β₆e₂ + γ₆e₃`. -/
lemma c2_R2 : ID (sig (T2 a6 b1 b2 b3 b4 b5 b6 g1 g2 g3 g4 g5 g6)) (e 0) (v4 0 x2 x3 0) (e 3) (e 3)
    = (-6 : K) • (v4 0 x2 x3 0 * v4 a6 b6 g6 0 - (v4 0 x2 x3 0 * e 3) * e 3) := by
  ext k
  simp only [ID, coord_add, coord_sub, coord_smul, coord_mul, coord_sig, coord_e, coord_v4,
    Fin.sum_univ_four]
  fin_cases k <;> simp [T31, prod31] <;> ring

/-- (R3): `ID(e₄,e₄,e₄,e₁) = 8Ψ(z₀)`, `z₀ = β₆e₂ + γ₆e₃`. -/
lemma c2_R3 : ID (sig (T2 a6 b1 b2 b3 b4 b5 b6 g1 g2 g3 g4 g5 g6)) (e 3) (e 3) (e 3) (e 0)
    = (8 : K) • (v4 0 b6 g6 0 * e 3) := by
  ext k
  simp only [ID, coord_add, coord_sub, coord_smul, coord_mul, coord_sig, coord_e, coord_v4,
    Fin.sum_univ_four]
  fin_cases k <;> simp [T31, prod31] <;> ring

end R123

/-! ### Case 2(e) (`Ψ = 0`): the values through the associator `(x,y,w) = (xy)w - x(yw)` -/

section Assoc

/-- The algebra of Case 2(e). -/
abbrev T2e : Table K 4 := TABLE_E

local notation "A" => TAlg (T2e a6 b1 b2 b3 b6 g1 g2 g3 g6)

lemma c2e_2222 : ID (sig (T2e a6 b1 b2 b3 b6 g1 g2 g3 g6)) (e 1) (e 1) (e 1) (e 1)
    = (-3 * g1) • ((e 1 * e 1) * e 2 - e 1 * (e 1 * e 2) : A) := by
  ext k
  simp only [ID, coord_add, coord_sub, coord_smul, coord_mul, coord_sig, coord_e,
    Fin.sum_univ_four]
  fin_cases k <;> simp [T31, prod31] <;> ring

lemma c2e_2424 : ID (sig (T2e a6 b1 b2 b3 b6 g1 g2 g3 g6)) (e 1) (e 3) (e 1) (e 3)
    = g6 • ((e 1 * e 1) * e 2 - e 1 * (e 1 * e 2) : A) := by
  ext k
  simp only [ID, coord_add, coord_sub, coord_smul, coord_mul, coord_sig, coord_e,
    Fin.sum_univ_four]
  fin_cases k <;> simp [T31, prod31] <;> ring

lemma c2e_2434 : ID (sig (T2e a6 b1 b2 b3 b6 g1 g2 g3 g6)) (e 1) (e 3) (e 2) (e 3)
    = (-b6) • ((e 1 * e 1) * e 2 - e 1 * (e 1 * e 2) : A) := by
  ext k
  simp only [ID, coord_add, coord_sub, coord_smul, coord_mul, coord_sig, coord_e,
    Fin.sum_univ_four]
  fin_cases k <;> simp [T31, prod31] <;> ring

lemma c2e_3333 : ID (sig (T2e a6 b1 b2 b3 b6 g1 g2 g3 g6)) (e 2) (e 2) (e 2) (e 2)
    = (-3 * b3) • ((e 2 * e 2) * e 1 - e 2 * (e 2 * e 1) : A) := by
  ext k
  simp only [ID, coord_add, coord_sub, coord_smul, coord_mul, coord_sig, coord_e,
    Fin.sum_univ_four]
  fin_cases k <;> simp [T31, prod31] <;> ring

end Assoc

end Structurable.Th31
'''

def write(path, text):
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)

s = head22
for name, doc, ov, quad, vec in th22:
    s += lemma("ID22_" + name, doc, T22(**ov), quad, vec).replace("TABLEDEFS", "T22, prod22")
s += "end Structurable.Th22\n"
write(os.path.join(root, "Structurable", "Section2Th22.lean"), s)

s = head31
for name, doc, ov, quad, vec in th31:
    s += lemma("ID31_" + name, doc, T31(**ov), quad, vec).replace("TABLEDEFS", "T31, prod31")
tl0a = T31(**L0a).replace("T31 ⟨", "T31 (⟨").replace("⟩", "⟩ : P31 K)")
te = T31(**dict(L0a, b4="0", g4="0", b5="0", g5="0")).replace("T31 ⟨", "T31 (⟨").replace("⟩", "⟩ : P31 K)")
s += tail31.replace("TABLE_L0A", tl0a).replace("TABLE_E", te)
write(os.path.join(root, "Structurable", "Section2Th31.lean"), s)
print("Th22:", len(th22), "lemmas; Th31:", len(th31) + 7, "lemmas")
