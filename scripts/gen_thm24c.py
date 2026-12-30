"""Theorem 24: completeness and pairwise non-isomorphism (generated).

Reads the rows (scripts/thm24.json, written by gen_thm24.py), the character lists
(Section5Prop23.lean, Section5Prop23b.lean), the orbit and non-orbit lemmas
(Section5Prop23C.lean, Section5Prop23Cb.lean) and writes Structurable/Section5Thm24C.lean.

Run:  python -X utf8 scripts/gen_thm24c.py
"""
import os, re, json
import sympy as sp

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S = lambda f: open(os.path.join(root, "Structurable", f), encoding="utf-8").read()

rows = json.load(open(os.path.join(root, "scripts", "thm24.json"), encoding="utf-8"))
I = sp.Symbol("I")

def split_top(s):
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([": depth += 1
        if ch in ")]": depth -= 1
        if ch == "," and depth == 0:
            out.append(cur); cur = ""
        else:
            cur += ch
    out.append(cur)
    return [x.strip() for x in out]

def parse_vec(txt):
    txt = txt.strip()
    assert txt.startswith("![") and txt.endswith("]"), txt
    items = split_top(txt[2:-1])
    vals = []
    for it in items:
        e = it.replace(": K", "").replace(":K", "")
        vals.append(sp.nsimplify(sp.sympify(e, locals={"I": I})))
    return tuple(vals)

def jvec(v):
    return tuple(sp.sympify(x.replace("I", "I"), locals={"I": I}) for x in v)

# ---------- characters ----------
chars = {}
for m in re.finditer(r"theorem (\w+)_chars \{K : Type\*\} \[Field K\] \[CharZero K\] \(cv : Fin 4 → K\) :\s*"
                     r"IsTabChar \((\w+)\.tableK K\) cv ↔ (.*?) := by", S("Section5Prop23.lean"), re.S):
    rhs = " ".join(m.group(3).split())
    if rhs == "False":
        chars[m.group(1)] = []
    else:
        chars[m.group(1)] = [p.strip()[len("cv = "):] for p in rhs.split(" ∨ ")]

ALGS = (["A%02d" % i for i in range(1, 25) if i != 14] + ["B%02d" % i for i in range(1, 14)]
        + ["J%02d" % i for i in range(1, 17)] + ["S%02d" % i for i in range(1, 6)])
for a in ALGS:
    if a != "A20":
        assert a in chars, a

# ---------- orbit / non-orbit lemmas ----------
orb = []     # (hull, u, v, term)   term : CharOrbit hull u v
nonorb = []  # (hull, u, v, term)   term : ¬ CharOrbit hull u v
for f in ["Section5Prop23C.lean", "Section5Prop23Cb.lean"]:
    src = S(f)
    for m in re.finditer(r"theorem (\w+)_(orbit\d+) : CharOrbit \((\w+)\.tableK K\) (!\[.*?\]) (!\[.*?\]) :=", src):
        orb.append((m.group(3), parse_vec(m.group(4)), parse_vec(m.group(5)),
                    f"(Paper.{m.group(1)}_{m.group(2)} (K := K))"))
    for m in re.finditer(r"theorem (\w+)_not_orbit :\s*¬ CharOrbit \((\w+)\.tableK K\) (!\[.*?\]) (!\[.*?\]) :=", src, re.S):
        nonorb.append((m.group(2), parse_vec(m.group(3)), parse_vec(m.group(4)),
                       f"(Paper.{m.group(1)}_not_orbit (K := K))"))
# A20: orbit with the parameter I
orb.append(("A20", (1, 0, I, 0), (1, 0, -I, 0), "(Paper.A20_orbit (K := K) I)"))

def path(hull, u, v):
    """A term of type CharOrbit hull u v, composed from the orbit lemmas, or None."""
    edges = []
    for (h, a, b, t) in orb:
        if h != hull: continue
        edges.append((a, b, t)); edges.append((b, a, f"{t}.symm"))
    from collections import deque
    prev = {u: None}
    q = deque([u])
    while q:
        x = q.popleft()
        for (a, b, t) in edges:
            if a == x and b not in prev:
                prev[b] = (x, t); q.append(b)
    if v not in prev: return None
    ts = []
    x = v
    while prev[x] is not None:
        x0, t = prev[x]; ts.append(t); x = x0
    ts.reverse()
    if not ts: return "CharOrbit.refl'"
    term = ts[0]
    for t in ts[1:]:
        term = f"({term}.trans' {t})"
    return term

# ---------- rows ----------
R = [r for r in rows if r["name"] != "A19"]
for r in R:
    r["cvv"] = tuple(sp.sympify(x, locals={"I": I}) for x in r["cv"])
    if r["name"] == "A22":
        r["cvv"] = (1, 0, -I, 0)

def vtext(hull, v):
    """the text of v as written in the characters lemma of `hull`"""
    if hull == "A20":
        return "![1, 0, I, 0]" if v == (1, 0, I, 0) else "![1, 0, -I, 0]"
    for t in chars[hull]:
        if parse_vec(t) == tuple(sp.nsimplify(x) for x in v):
            return t
    raise Exception((hull, v))

def char_list(hull):
    if hull == "A20":
        return [(1, 0, I, 0), (1, 0, -I, 0)]
    return [parse_vec(t) for t in chars[hull]]

def row_term(r):
    n = r["name"]
    if n == "A22":
        return "(Paper3.A22_thm24 K I (hr I hI))"
    if n == "B10":
        return "(Paper3.B10_thm24 K s (hr2 s hs))"
    return f"(Paper3.{n}_thm24 K)"

def cv_proof(r):
    n = r["name"]
    if n == "A22":
        return "(by funext l; fin_cases l <;> simp [Paper3.A22_data, QuadraticAlgebra.lift, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one])"
    if n == "B10":
        return "(by funext l; fin_cases l <;> simp [Paper3.B10_data, QuadraticAlgebra.lift, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one])"
    return f"(by funext l; fin_cases l <;> norm_num [Paper3.{n}_data])"

out = []
W = out.append
W("""import Structurable.Section2Thm7
import Structurable.Section5Rows
import Structurable.Section5A19
import Structurable.Section5Prop23C
import Structurable.Section5Prop23Cb

/-!
# Theorem 24: completeness and non-isomorphism (generated by `scripts/gen_thm24c.py`)

Over an algebraically closed field `K` of characteristic `0`:

* **completeness** (`thm24_exists`): every `3`-dimensional (non-unital) structurable algebra
  `𝒜` is isomorphic to a row of the table of Theorem 24 or to `𝔄₁₉^α`.  The proof is the one
  of the paper: `𝒜#` is a unital structurable algebra of dimension `4` (Theorem 22), hence
  isomorphic to an algebra `ℬ` of Theorem 7 (which uses Martin's classification [37] of Jordan
  algebras, an explicit hypothesis `MartinHyp K`); the character `χ_𝒜` goes to a character of
  `ℬ`, which is one of those of Proposition 23; an automorphism moves it to the representative
  of its orbit, and the row of the table gives `𝒜 ≅ ker χ`;
* **non-isomorphism** (`thm24_noniso`, `thm24_A19`): distinct rows are not isomorphic
  (different hulls by Theorem 16, the same hull by the non-orbit lemmas of Proposition 23),
  and `𝔄₁₉^α ≅ 𝔄₁₉^β` iff `α = β`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Structurable.Th24C

open Structurable Module

variable {K : Type*} [Field K] [CharZero K]

section General

variable {A : Type*} [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
  [SMulCommClass K A A] {σ : A →ₗ[K] A}

/-- An isomorphism with involution as an isomorphism of non-unital algebras. -/
def toNU {B C : Type*} [NonUnitalNonAssocRing B] [Module K B] [NonUnitalNonAssocRing C]
    [Module K C] {σB : B →ₗ[K] B} {σC : C →ₗ[K] C} (φ : IsoInv σB σC) : InvIsoNU σB σC :=
  ⟨φ.toLinearEquiv, φ.map_mul', φ.map_invol'⟩

/-- … and back. -/
def ofNU {B C : Type*} [NonUnitalNonAssocRing B] [Module K B] [NonUnitalNonAssocRing C]
    [Module K C] {σB : B →ₗ[K] B} {σC : C →ₗ[K] C} (φ : InvIsoNU σB σC) : IsoInv σB σC :=
  ⟨φ.toLinearEquiv, φ.map_mul', φ.map_invol'⟩

theorem _root_.Structurable.CharOrbit.refl' {B : Table K 4} {u : Fin 4 → K} : CharOrbit B u u :=
  ⟨⟨LinearEquiv.refl K _, fun _ _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

theorem _root_.Structurable.CharOrbit.trans' {B : Table K 4} {u v w : Fin 4 → K} (h1 : CharOrbit B u v)
    (h2 : CharOrbit B v w) : CharOrbit B u w := by
  obtain ⟨φ, hφ⟩ := h1
  obtain ⟨ψ, hψ⟩ := h2
  exact ⟨φ.trans ψ, fun x => by
    show charOf B w (ψ.toLinearEquiv (φ.toLinearEquiv x)) = _
    rw [hψ, hφ]⟩

theorem cvfix {T : Table K 3} {h : ℕ} {B : Table K 4} {M : Fin 3 → Fin 4 → K} {c c' : Fin 4 → K}
    (R : Row24 K T h B M c) (hc : c = c') : Row24 K T h B M c' := hc ▸ R

/-- The character `χ_𝒜` of `𝒜#`, carried to a table `B` by an isomorphism. -/
theorem char_of_iso {B : Table K 4} (hL : ∀ j k, B.c 0 j k = if j = k then 1 else 0)
    (φ : IsoInv (hullInv σ) (TAlg.sig B)) :
    ∃ cv, IsTabChar B cv ∧ ∀ x, charOf B cv (φ.toLinearEquiv x) = x.fst := by
  set χ : TAlg B →ₗ[K] K := hullChar ∘ₗ φ.toLinearEquiv.symm.toLinearMap with hχ
  have hval : ∀ y, χ y = (φ.toLinearEquiv.symm y).fst := fun y => rfl
  have hs : ∀ y, φ.toLinearEquiv.symm y = φ.symm.toLinearEquiv y := fun _ => rfl
  have hc : IsInvChar (TAlg.sig B) χ := by
    refine ⟨fun x y => ?_, fun h => ?_, fun x => ?_⟩
    · rw [hval, hval, hval, hs, hs, hs, φ.symm.map_mul', Unitization.fst_mul]
    · apply (hullChar_isInvChar σ).ne_zero
      refine LinearMap.ext fun x => ?_
      have := congrArg (fun f : TAlg B →ₗ[K] K => f (φ.toLinearEquiv x)) h
      simpa [hval] using this
    · rw [hval, hval, hs, hs, φ.symm.map_invol']
      exact (hullChar_isInvChar σ).map_inv _
  refine ⟨fun l => χ (TAlg.e l), (isInvChar_iff B hL χ).1 hc, fun x => ?_⟩
  rw [← eq_charOf B χ, hval, LinearEquiv.symm_apply_apply]

/-- The key step: `𝒜# ≅ ℬ` carrying `χ_𝒜` to `χ`, `χ` in the orbit of the character of a row
`T` ⟹ `𝒜 ≅ T`. -/
theorem iso_of_hull {T : Table K 3} {h : ℕ} {B : Table K 4} {M : Fin 3 → Fin 4 → K}
    {cv cv' : Fin 4 → K} (φ : InvIsoNU (hullInv σ) (TAlg.sig B))
    (hφ : ∀ x, charOf B cv (φ.toLinearEquiv x) = x.fst) (ho : CharOrbit B cv cv')
    (R : Row24 K T h B M cv') : Nonempty (InvIsoNU σ (TAlg.sig T)) := by
  obtain ⟨ψ, hψ⟩ := ho
  obtain ⟨-, -, -, Φ, -, hΦ⟩ := R
  let Θ := (φ.trans ψ).trans Φ.symm
  refine thm22_iso.2 ⟨⟨Θ.toLinearEquiv, Θ.map_mul', Θ.map_invol'⟩, fun x => ?_⟩
  show (Φ.toLinearEquiv.symm (ψ.toLinearEquiv (φ.toLinearEquiv x))).fst = x.fst
  rw [← hΦ, LinearEquiv.apply_symm_apply, hψ, hφ]

end General

section Rows

/-- An isomorphism of two rows gives an isomorphism of their hulls carrying one character to
the other. -/
theorem hull_of_iso {T T' : Table K 3} {h h' : ℕ} {B B' : Table K 4} {M M' : Fin 3 → Fin 4 → K}
    {cv cv' : Fin 4 → K} (R : Row24 K T h B M cv) (R' : Row24 K T' h' B' M' cv')
    (ψ : InvIsoNU (TAlg.sig T) (TAlg.sig T')) :
    ∃ Θ : InvIsoNU (TAlg.sig B) (TAlg.sig B'), ∀ x, charOf B' cv' (Θ.toLinearEquiv x) = charOf B cv x := by
  obtain ⟨-, -, -, Φ, -, hΦ⟩ := R
  obtain ⟨-, -, -, Φ', -, hΦ'⟩ := R'
  obtain ⟨φ, hφ⟩ := thm22_iso.1 ⟨ψ⟩
  let φ' : InvIsoNU (hullInv (TAlg.sig T)) (hullInv (TAlg.sig T')) :=
    ⟨φ.toLinearEquiv, φ.map_mul', φ.map_invol'⟩
  refine ⟨(Φ.symm.trans φ').trans Φ', fun x => ?_⟩
  show charOf B' cv' (Φ'.toLinearEquiv (φ.toLinearEquiv (Φ.toLinearEquiv.symm x))) = _
  rw [hΦ', hφ, ← hΦ, LinearEquiv.apply_symm_apply]

theorem noniso_hull {a b : Paper.Alg} (hab : a ≠ b) {T T' : Table K 3} {h h' : ℕ}
    {M M' : Fin 3 → Fin 4 → K} {cv cv' : Fin 4 → K}
    (R : Row24 K T h (a.spec.tableK K) M cv) (R' : Row24 K T' h' (b.spec.tableK K) M' cv') :
    IsEmpty (InvIsoNU (TAlg.sig T) (TAlg.sig T')) :=
  ⟨fun ψ => by
    obtain ⟨Θ, -⟩ := hull_of_iso R R' ψ
    exact ((Paper.thm16 K).1 a b hab).false (ofNU Θ)⟩

theorem noniso_orbit {T T' : Table K 3} {h h' : ℕ} {B : Table K 4} {M M' : Fin 3 → Fin 4 → K}
    {cv cv' : Fin 4 → K} (hno : ¬ CharOrbit B cv cv')
    (R : Row24 K T h B M cv) (R' : Row24 K T' h' B M' cv') :
    IsEmpty (InvIsoNU (TAlg.sig T) (TAlg.sig T')) :=
  ⟨fun ψ => hno (hull_of_iso R R' ψ)⟩

end Rows
""")

# Row3 type
names = [r["name"] for r in R]
W("/-- The rows of the table of Theorem 24 (without the family `𝔄₁₉^α`). -/")
W("inductive Row3 | " + " | ".join(names))
W("  deriving DecidableEq, Fintype")
W("")
W("/-- The multiplication table of a row. -/")
W("def Row3.spec : Row3 → Spec3")
for n in names:
    W(f"  | .{n} => Paper3.{n}_spec")
W("")
W("/-- The number `h` of the type `(h, 3 - h)` of a row. -/")
W("def Row3.h : Row3 → ℕ")
for r in R:
    W(f"  | .{r['name']} => {r['h']}")
W("")
W("/-- The hull of a row (an algebra of Theorem 7). -/")
W("def Row3.hull : Row3 → Paper.Alg")
for r in R:
    W(f"  | .{r['name']} => .{r['hull']}")
W("")

W("""lemma hr (I : K) (hI : I * I = -1) : I * I = (-1 : ℚ) • 1 + (0 : ℚ) • I := by
  rw [hI]; simp

lemma hr2 (s : K) (hs : s * s = 2) : s * s = (2 : ℚ) • 1 + (0 : ℚ) • s := by
  rw [hs]; simp

/-- Every row is a row of the table: `Row24` with its hull. -/
theorem Row3.row [IsAlgClosed K] (r : Row3) :
    ∃ M cv, Row24 K (r.spec.tableK K) r.h (r.hull.spec.tableK K) M cv := by
  obtain ⟨I, hI'⟩ := IsAlgClosed.exists_eq_mul_self (-1 : K)
  have hI : I * I = -1 := hI'.symm
  obtain ⟨s, hs'⟩ := IsAlgClosed.exists_eq_mul_self (2 : K)
  have hs : s * s = 2 := hs'.symm
  cases r""")
for r in R:
    W(f"  case {r['name']} => exact ⟨_, _, {row_term(r)}⟩")
W("")

# per-hull cases
hulls = sorted(set(ALGS))
W("section Cases")
W("variable [IsAlgClosed K] {A : Type*} [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]")
W("  [SMulCommClass K A A] {σ : A →ₗ[K] A}")
W("")
for a in hulls:
    rws = [r for r in R if r["hull"] == a]
    W(f"theorem case_{a} (φ : InvIsoNU (hullInv σ) (TAlg.sig (Paper.{a}.tableK K))) {{cv : Fin 4 → K}}")
    W(f"    (hcv : IsTabChar (Paper.{a}.tableK K) cv) (hφ : ∀ x, charOf _ cv (φ.toLinearEquiv x) = x.fst) :")
    W(f"    ∃ r : Row3, Nonempty (InvIsoNU σ (TAlg.sig (r.spec.tableK K))) := by")
    if a == "B12":
        W("  obtain ⟨s, hs'⟩ := IsAlgClosed.exists_eq_mul_self (2 : K)")
        W("  have hs : s * s = 2 := hs'.symm")
    if a == "A20":
        W("  obtain ⟨I, hI'⟩ := IsAlgClosed.exists_eq_mul_self (-1 : K)")
        W("  have hI : I * I = -1 := hI'.symm")
        W("  rcases (Paper.A20_chars I hI cv).1 hcv with rfl | rfl")
    else:
        cl = chars[a]
        if not cl:
            W(f"  exact ((Paper.{a}_chars cv).1 hcv).elim")
            W("")
            continue
        pat = " | ".join(["rfl"] * len(cl))
        W(f"  rcases (Paper.{a}_chars cv).1 hcv with {pat}")
    for v in char_list(a):
        # find a row with this hull whose character is in the orbit of v
        done = False
        for r in rws:
            p = path(a, v, r["cvv"])
            if p is None: continue
            W(f"  · exact ⟨.{r['name']}, iso_of_hull φ hφ {p}")
            W(f"      (cvfix {row_term(r)} {cv_proof(r)})⟩")
            done = True
            break
        assert done, (a, v)
    W("")
W("end Cases")
W("")

# main theorem
W("""/-- **Theorem 24, completeness.** Over an algebraically closed field of characteristic `0`
(with Martin's classification [37] of `4`-dimensional Jordan algebras as the hypothesis
`MartinHyp K`), every `3`-dimensional structurable algebra is isomorphic to a row of the table
or to `𝔄₁₉^α` for some `α`. -/
theorem thm24_exists [IsAlgClosed K] (hM : MartinHyp K) {A : Type*} [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hA : finrank K A = 3) {σ : A →ₗ[K] A} (hS : IsStructurableNU σ) :
    (∃ r : Row3, Nonempty (InvIsoNU σ (TAlg.sig (r.spec.tableK K)))) ∨
      ∃ α : K, Nonempty (InvIsoNU σ (TAlg.sig (Paper3.A19 α))) := by
  haveI : FiniteDimensional K (Unitization K A) := by
    let e : Unitization K A ≃ₗ[K] K × A :=
      { toFun := fun x => (x.fst, x.snd)
        invFun := fun p => Unitization.inl p.1 + Unitization.inr p.2
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl
        left_inv := fun x => Unitization.inl_fst_add_inr_snd_eq x
        right_inv := fun p => by ext <;> simp }
    exact Module.Finite.equiv e.symm
  have h4 : finrank K (Unitization K A) = 4 := by rw [finrank_hull, hA]
  rcases thm7_exists hM h4 (show IsStructurable (hullInv σ) from hS) with ⟨a, ⟨φ⟩⟩ | ⟨α, ⟨φ⟩⟩
  · left
    obtain ⟨cv, hcv, hφ⟩ := char_of_iso (a.spec.tableK_c_zero_left K (Paper.D_ne a)) φ
    cases a""")
for a in hulls:
    W(f"    case {a} => exact case_{a} (toNU φ) hcv hφ")
W("""  · right
    obtain ⟨cv, hcv, hφ⟩ := char_of_iso (B := A14 α) (fun j k => by simp [A14]) φ
    obtain rfl := (Paper.A14_chars α cv).1 hcv
    exact ⟨α, iso_of_hull (toNU φ) hφ CharOrbit.refl' (cvfix (Paper3.A19_thm24 α)
      (by funext l; fin_cases l <;> simp [Paper3.A19cv]))⟩
""")

# non-isomorphism
pairs = []
for i, r in enumerate(R):
    for j, s in enumerate(R):
        if i != j and r["hull"] == s["hull"]:
            pairs.append((r, s))

def nonorb_term(hull, u, v):
    """a term of type ¬ CharOrbit hull u v"""
    for (h, p, q, t) in nonorb:
        if h != hull: continue
        P1 = path(hull, p, u); P2 = path(hull, v, q)
        if P1 is not None and P2 is not None:
            return f"(fun ho => {t} (({P1}.trans' ho).trans' {P2}))"
        P1 = path(hull, p, v); P2 = path(hull, u, q)
        if P1 is not None and P2 is not None:
            return f"(fun ho => {t} (({P1}.trans' ho.symm).trans' {P2}))"
    raise Exception(("no non-orbit lemma", hull, u, v))

W("/-- The rows `𝔍₀₁, …, 𝔍₂₀` of type `(3,0)`. -/")
W("def Jrows : List Row3 := [" + ", ".join("." + r["name"] for r in R if r["h"] == 3) + "]")
W("")
W("theorem Jrows_complete : ∀ r : Row3, r.h = 3 → r ∈ Jrows := by decide")
W("")
W("theorem Srows_complete : ∀ r : Row3, r.h = 0 → r = .S01 ∨ r = .S02 := by decide")
W("")
W("/-- The pairs of distinct rows with the same hull. -/")
W("def samePairs : List (Row3 × Row3) := [" + ", ".join(f"(.{r['name']}, .{s['name']})" for r, s in pairs) + "]")
W("")
W("theorem samePairs_complete : ∀ r r' : Row3, r ≠ r' → r.hull = r'.hull → (r, r') ∈ samePairs := by")
W("  decide")
W("")
W("""section NonIso
variable [IsAlgClosed K]

theorem same_hull (r r' : Row3) (hne : r ≠ r') (hh : r.hull = r'.hull) :
    IsEmpty (InvIsoNU (TAlg.sig (r.spec.tableK K)) (TAlg.sig (r'.spec.tableK K))) := by
  obtain ⟨I, hI'⟩ := IsAlgClosed.exists_eq_mul_self (-1 : K)
  have hI : I * I = -1 := hI'.symm
  have hm := samePairs_complete r r' hne hh
  simp only [samePairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm""")
W("  rcases hm with " + " | ".join(["⟨rfl, rfl⟩"] * len(pairs)))
for r, s in pairs:
    t = nonorb_term(r["hull"], r["cvv"], s["cvv"])
    W(f"  · exact noniso_orbit (B := Paper.{r['hull']}.tableK K) (cv := {vtext(r['hull'], r['cvv'])}) (cv' := {vtext(s['hull'], s['cvv'])}) {t}")
    W(f"      (cvfix {row_term(r)} {cv_proof(r)})")
    W(f"      (cvfix {row_term(s)} {cv_proof(s)})")
W("""
/-- **Theorem 24, non-isomorphism.** Distinct rows of the table are not isomorphic. -/
theorem thm24_noniso (r r' : Row3) (hne : r ≠ r') :
    IsEmpty (InvIsoNU (TAlg.sig (r.spec.tableK K)) (TAlg.sig (r'.spec.tableK K))) := by
  by_cases hh : r.hull = r'.hull
  · exact same_hull r r' hne hh
  · obtain ⟨M, cv, R⟩ := Row3.row (K := K) r
    obtain ⟨M', cv', R'⟩ := Row3.row (K := K) r'
    exact noniso_hull hh R R'

/-- **Theorem 24, the family `𝔄₁₉^α`**: `𝔄₁₉^α ≅ 𝔄₁₉^β` iff `α = β`, and no `𝔄₁₉^α` is
isomorphic to a row of the table. -/
theorem thm24_A19 :
    (∀ α β : K, Nonempty (InvIsoNU (TAlg.sig (Paper3.A19 α)) (TAlg.sig (Paper3.A19 β))) ↔ α = β) ∧
    ∀ (α : K) (r : Row3), IsEmpty (InvIsoNU (TAlg.sig (Paper3.A19 α)) (TAlg.sig (r.spec.tableK K))) := by
  refine ⟨fun α β => ⟨fun ⟨ψ⟩ => ?_, fun h => h ▸ ⟨⟨LinearEquiv.refl K _, fun _ _ => rfl, fun _ => rfl⟩⟩⟩,
    fun α r => ⟨fun ψ => ?_⟩⟩
  · obtain ⟨Θ, -⟩ := hull_of_iso (Paper3.A19_thm24 α) (Paper3.A19_thm24 β) ψ
    exact (Paper.thm16 K).2.2 α β |>.1 ⟨ofNU Θ⟩
  · obtain ⟨M, cv, R⟩ := Row3.row (K := K) r
    obtain ⟨Θ, -⟩ := hull_of_iso (Paper3.A19_thm24 α) R ψ
    exact ((Paper.thm16 K).2.1 α r.hull).false (ofNU Θ)

/-- **Theorem 24** (completeness and non-isomorphism together). -/
theorem thm24 (hM : MartinHyp K) {A : Type*} [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hA : finrank K A = 3) {σ : A →ₗ[K] A} (hS : IsStructurableNU σ) :
    ((∃ r : Row3, Nonempty (InvIsoNU σ (TAlg.sig (r.spec.tableK K)))) ∨
      ∃ α : K, Nonempty (InvIsoNU σ (TAlg.sig (Paper3.A19 α)))) ∧
    (∀ r r' : Row3, r ≠ r' →
      IsEmpty (InvIsoNU (TAlg.sig (r.spec.tableK K)) (TAlg.sig (r'.spec.tableK K)))) ∧
    (∀ α β : K, Nonempty (InvIsoNU (TAlg.sig (Paper3.A19 α)) (TAlg.sig (Paper3.A19 β))) ↔ α = β) ∧
    ∀ (α : K) (r : Row3), IsEmpty (InvIsoNU (TAlg.sig (Paper3.A19 α)) (TAlg.sig (r.spec.tableK K))) :=
  ⟨thm24_exists hM hA hS, thm24_noniso, thm24_A19.1, thm24_A19.2⟩

/-- The type of a row. -/
theorem Row3.type (r : Row3) : type (TAlg.sig (r.spec.tableK K)) = (r.h, 3 - r.h) := by
  obtain ⟨M, cv, R⟩ := Row3.row (K := K) r
  exact R.2.1

/-- **Remark 25 (B), "exactly"**: a `3`-dimensional structurable algebra of type `(3,0)`
(i.e. a Jordan algebra with the identity involution, Remark 20 (C)) is isomorphic to one of
`𝔍₀₁, …, 𝔍₂₀`. -/
theorem rem25_jordan (hM : MartinHyp K) {A : Type*} [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hA : finrank K A = 3) {σ : A →ₗ[K] A} (hS : IsStructurableNU σ) (ht : type σ = (3, 0)) :
    ∃ r ∈ Jrows, Nonempty (InvIsoNU σ (TAlg.sig (r.spec.tableK K))) := by
  rcases thm24_exists hM hA hS with ⟨r, ⟨ψ⟩⟩ | ⟨α, ⟨ψ⟩⟩
  · have e := (ofNU ψ).type_eq
    rw [ht, Row3.type] at e
    have hr : r.h = 3 := (Prod.mk.inj e).1.symm
    exact ⟨r, Jrows_complete r hr, ⟨ψ⟩⟩
  · have e := (ofNU ψ).type_eq
    rw [ht, (Paper3.A19_thm24 α).2.1] at e
    exact absurd (Prod.mk.inj e).1 (by norm_num)

/-- **Remark 25 (C), "only"**: a `3`-dimensional structurable algebra of type `(0,3)` is
isomorphic to `𝔖₀₁` or `𝔖₀₂`. -/
theorem rem25_skew (hM : MartinHyp K) {A : Type*} [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hA : finrank K A = 3) {σ : A →ₗ[K] A} (hS : IsStructurableNU σ) (ht : type σ = (0, 3)) :
    Nonempty (InvIsoNU σ (TAlg.sig (Paper3.S01_spec.tableK K))) ∨
      Nonempty (InvIsoNU σ (TAlg.sig (Paper3.S02_spec.tableK K))) := by
  rcases thm24_exists hM hA hS with ⟨r, ⟨ψ⟩⟩ | ⟨α, ⟨ψ⟩⟩
  · have e := (ofNU ψ).type_eq
    rw [ht, Row3.type] at e
    have hr : r.h = 0 := (Prod.mk.inj e).1.symm
    rcases Srows_complete r hr with rfl | rfl
    · exact Or.inl ⟨ψ⟩
    · exact Or.inr ⟨ψ⟩
  · have e := (ofNU ψ).type_eq
    rw [ht, (Paper3.A19_thm24 α).2.1] at e
    exact absurd (Prod.mk.inj e).1 (by norm_num)

end NonIso

end Structurable.Th24C""")

open(os.path.join(root, "Structurable", "Section5Thm24C.lean"), "w", encoding="utf-8", newline="\n").write("\n".join(out) + "\n")
print("rows", len(R), "pairs", len(pairs), "orbits", len(orb), "nonorbits", len(nonorb))
