"""Generate Structurable/Section5Str.lean: the variety Str_(h,3-h), its closedness, isomorphisms
versus orbits, and the covering of Str by the orbits of the rows of Theorem 24."""
import os

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
out = os.path.join(root, "Structurable", "Section5Str.lean")

rows21 = ["A01", "A02", "A03", "A04", "A05", "A06", "A07", "A08", "A09", "A10", "A11", "A12",
          "A13", "A14", "A15", "A16", "A17", "A18", "A20", "A21", "A22", "A23", "A24", "A25"]
rows12 = ["B%02d" % i for i in range(1, 11)]

HEAD = r'''import Structurable.Section5Zariski
import Structurable.Section5Thm24C
import Structurable.Section5TransRows

/-!
# The variety `𝔖𝔱𝔯_(h,3-h)` of structure constants

* `tbl h c` — the table of `c : SC K` with the involution of type `(h, 3-h)`
  (`ēᵢ = eᵢ` for `i < h`, `ēᵢ = -eᵢ` otherwise); `Str h` — the structures `c` with
  `(K³, c, ¯)` structurable (Definition 19);
* **`Str_eq`, `isClosed_Str`** — `Str h` is the zero set of explicit polynomials in the
  structure constants (the involution conditions and the coordinates of `ID` on the basis of the
  unital hull, computed over `K[c_{ijk}]` and specialized), hence Zariski-closed;
* `isoOfBasis`, **`Str_orbit`** — a change of basis `g ∈ 𝔾` is an isomorphism of algebras with
  involution, so `Str h` is `𝔾`-stable; `closure_orbit_subset_Str`;
* **`mem_orbit_of_iso`** — conversely an isomorphism of algebras with involution gives a block
  change of basis;
* `tab21`, `tab12`, `A19_tab` — the tables of Theorem 24 are the structure constants `T21`,
  `T12`, `A19` of Section 5.5 (checked entry by entry);
* **`Str21_cover`, `Str12_cover`** — with Theorem 24 (hypothesis `MartinHyp`): every point of
  `𝔖𝔱𝔯_(2,1)` lies in the orbit of a row `T21 j` or of some `𝔄₁₉^α`; every point of
  `𝔖𝔱𝔯_(1,2)` lies in the orbit of a row `T12 j`.
-/

namespace Structurable.Deg

open MvPolynomial Matrix TAlg Finset Th24C Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

attribute [local instance] zariski

variable {K : Type*} [Field K]

/-- The signs of the involution of type `(h, 3-h)`. -/
def sgn {R : Type*} [Ring R] (h : ℕ) (i : Fin 3) : R := if (i : ℕ) < h then 1 else -1

/-- The table of `c` with the involution of type `(h, 3-h)`. -/
def tbl {R : Type*} [Ring R] (h : ℕ) (c : Fin 3 → Fin 3 → Fin 3 → R) : Table R 3 := ⟨c, sgn h⟩

/-- **`𝔖𝔱𝔯_(h,3-h)`**: the structure constants of `3`-dimensional structurable algebras of type
`(h, 3-h)` (with the involution fixed as above). -/
def Str (h : ℕ) : Set (SC K) := {c | IsStructurableNU (TAlg.sig (tbl h c))}

lemma table_ext {R : Type*} {n : ℕ} {t t' : Table R n} (hc : t.c = t'.c) (hs : t.s = t'.s) :
    t = t' := by
  cases t; cases t'; simp_all

/-! ## The unital hull as a `4`-dimensional table -/

/-- The table of the unital hull: `e₀` is the unit, `eᵢ₊₁ eⱼ₊₁ = ∑ cᵢⱼₖ eₖ₊₁`. -/
def hullT {R : Type*} [CommRing R] (t : Table R 3) : Table R 4 where
  c i j k := Fin.cases (motive := fun _ => R) (if j = k then 1 else 0)
    (fun i' => Fin.cases (motive := fun _ => R) (if i'.succ = k then 1 else 0)
      (fun j' => Fin.cases (motive := fun _ => R) 0 (fun k' => t.c i' j' k') k) j) i
  s i := Fin.cases (motive := fun _ => R) 1 t.s i

lemma hullT_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : Table R 3) :
    (hullT t).map φ = hullT (t.map φ) := by
  refine table_ext ?_ ?_
  · funext i j k
    cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
      simp [Table.map, hullT, apply_ite (⇑φ)]
  · funext i
    cases i using Fin.cases <;> simp [Table.map, hullT]

/-- The basis `u_a = e_{a+1}` of `𝒜` inside the hull. -/
def hM : Fin 3 → Fin 4 → K := fun a l => if l = a.succ then 1 else 0

def hN : Fin 4 → Fin 4 → K := fun i j => if i = j then 1 else 0

lemma hull_full (i j : Fin 4) : fullMat (hM (K := K)) i j = if i = j then 1 else 0 := by
  refine Fin.cases ?_ (fun a => ?_) i
  · simp [eq_comm]
  · simp [hM, eq_comm]

theorem hull_hyp (t : Table K 3) : RowHyp t (hullT t) hM hN := by
  refine ⟨fun j k => ?_, fun i k => ?_, ?_, fun a b l => ?_, fun a l => ?_, fun i j => ?_,
    fun i j => ?_⟩
  · simp [hullT]
  · cases i using Fin.cases <;> simp [hullT]
  · simp [hullT]
  · cases l using Fin.cases <;>
      simp [hullT, hM, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Fin.succ_inj,
        fun k : Fin 3 => (Fin.succ_ne_zero k).symm]
  · by_cases e : l = a.succ
    · subst e; simp [hullT, hM]
    · simp [hM, e]
  · simp [hull_full, hN]
  · simp [hull_full, hN]

variable [CharZero K]

lemma hullT_s_sq (h : ℕ) (c : SC K) (i : Fin 4) :
    (hullT (tbl h c)).s i * (hullT (tbl h c)).s i = 1 := by
  cases i using Fin.cases
  · simp [hullT]
  · simp only [hullT, tbl, sgn, Fin.cases_succ]; split_ifs <;> simp

/-- **Membership in `𝔖𝔱𝔯`**: the involution conditions and `ID = 0` on the basis of the hull. -/
theorem mem_Str_iff (h : ℕ) (c : SC K) :
    c ∈ Str h ↔ (∀ i j k, (hullT (tbl h c)).s k * (hullT (tbl h c)).c i j k =
        (hullT (tbl h c)).s i * (hullT (tbl h c)).s j * (hullT (tbl h c)).c j i k) ∧
      ∀ i j k l, ID (TAlg.sig (hullT (tbl h c))) (e i) (e j) (e k) (e l) = 0 := by
  show IsStructurable (hullInv (TAlg.sig (tbl h c))) ↔ _
  rw [(rowIso (hull_hyp (tbl h c))).isStructurable_iff]
  constructor
  · intro hS
    refine ⟨fun i j k => ?_, fun i j k l => (isStructurable_iff_ID hS.1).1 hS _ _ _ _⟩
    have := congrArg (fun v => coord v k) (hS.1.antimul (e i) (e j))
    simp only [coord_sig, coord_mul, coord_e, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    linear_combination this
  · rintro ⟨ha, hi⟩
    exact (isStructurable_iff_ID (sig_isInvolution (hullT_s_sq h c) ha)).2 (ID_zero_of_basis _ hi)

/-! ## `𝔖𝔱𝔯` is Zariski-closed -/

/-- The generic hull table over `K[c_{ijk}]`. -/
noncomputable def BR (h : ℕ) : Table (MvPolynomial Var K) 4 := hullT (tbl h fun i j k => X (i, j, k))

/-- The involution conditions as polynomials. -/
noncomputable def amP (h : ℕ) (q : Fin 4 × Fin 4 × Fin 4) : MvPolynomial Var K :=
  (BR h).s q.2.2 * (BR h).c q.1 q.2.1 q.2.2 - (BR h).s q.1 * (BR h).s q.2.1 * (BR h).c q.2.1 q.1 q.2.2

/-- The coordinates of `ID` on the basis, as polynomials in the structure constants. -/
noncomputable def idP (h : ℕ) (q : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) × Fin 4) : MvPolynomial Var K :=
  coord (ID (TAlg.sig (BR (K := K) h)) (e q.1.1) (e q.1.2) (e q.2.1.1) (e q.2.1.2)) q.2.2

/-- The polynomials defining `𝔖𝔱𝔯_(h,3-h)`. -/
noncomputable def strPolys (h : ℕ) : Set (MvPolynomial Var K) := Set.range (amP h) ∪ Set.range (idP h)

lemma BR_map (h : ℕ) (c : SC K) : (BR (K := K) h).map (eval (pt c)) = hullT (tbl h c) := by
  rw [BR, hullT_map]
  congr 1
  refine table_ext ?_ ?_
  · funext i j k; simp [Table.map, tbl, pt]
  · funext i; simp only [Table.map, tbl, sgn]; split_ifs <;> simp

omit [CharZero K] in
lemma coord_ID_map {R : Type*} [CommRing R] {n : ℕ} (φ : R →+* K) (t : Table R n)
    (i j k l m : Fin n) :
    coord (ID (TAlg.sig (t.map φ)) (e i) (e j) (e k) (e l)) m
      = φ (coord (ID (TAlg.sig t) (e i) (e j) (e k) (e l)) m) := by
  rw [← castMap_e φ i, ← castMap_e φ j, ← castMap_e φ k, ← castMap_e φ l, ← castMap_ID]; rfl

/-- **`𝔖𝔱𝔯_(h,3-h)` is the zero set of explicit polynomials.** -/
theorem Str_eq (h : ℕ) : Str (K := K) h = zeroSet (strPolys h) := by
  ext c
  rw [mem_Str_iff]
  have eA : ∀ q, eval (pt c) (amP (K := K) h q) =
      (hullT (tbl h c)).s q.2.2 * (hullT (tbl h c)).c q.1 q.2.1 q.2.2 -
        (hullT (tbl h c)).s q.1 * (hullT (tbl h c)).s q.2.1 * (hullT (tbl h c)).c q.2.1 q.1 q.2.2 := by
    intro q; rw [← BR_map]; simp only [amP, map_sub, map_mul]; rfl
  have eI : ∀ q, eval (pt c) (idP (K := K) h q) =
      coord (ID (TAlg.sig (hullT (tbl h c))) (e q.1.1) (e q.1.2) (e q.2.1.1) (e q.2.1.2)) q.2.2 := by
    intro q; rw [← BR_map, coord_ID_map]; rfl
  constructor
  · rintro ⟨ha, hi⟩ f (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · rw [eA, ha, sub_self]
    · rw [eI, hi]; rfl
  · intro hz
    refine ⟨fun i j k => ?_, fun i j k l => ?_⟩
    · have := hz _ (Or.inl ⟨(i, j, k), rfl⟩); rw [eA] at this; exact sub_eq_zero.1 this
    · ext m
      have := hz _ (Or.inr ⟨((i, j), (k, l), m), rfl⟩)
      rw [eI] at this
      exact this

/-- **`𝔖𝔱𝔯_(h,3-h)` is Zariski-closed.** -/
theorem isClosed_Str (h : ℕ) : IsClosed (Str (K := K) h) := isClosed_iff.2 ⟨_, Str_eq h⟩

/-! ## Changes of basis versus isomorphisms -/

omit [CharZero K] in
lemma coord_finsum {n : ℕ} {t : Table K n} {ι : Type*} (s : Finset ι) (f : ι → TAlg t)
    (l : Fin n) : coord (∑ i ∈ s, f i) l = ∑ i ∈ s, coord (f i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coord_add, ih]

omit [CharZero K] in
lemma expand {n : ℕ} {t : Table K n} (v : TAlg t) : v = ∑ k, coord v k • (e k : TAlg t) := by
  ext m
  rw [coord_finsum]
  simp [coord_e]

omit [CharZero K] in
/-- A block change of basis is an isomorphism of algebras with involution. -/
noncomputable def isoOfBasis (h : ℕ) {c c' : SC K} {g : Matrix (Fin 3) (Fin 3) K}
    (hg : IsBlock h g) (hdet : g.det ≠ 0) (hb : InBasis c g c') :
    InvIsoNU (TAlg.sig (tbl h c')) (TAlg.sig (tbl h c)) where
  toFun x := TAlg.ofFun (vecMul (fun i => coord x i) g)
  invFun x := TAlg.ofFun (vecMul (fun i => coord x i) g⁻¹)
  map_add' x y := by
    ext k
    show vecMul (fun i => coord (x + y) i) g k =
      vecMul (fun i => coord x i) g k + vecMul (fun i => coord y i) g k
    simp only [coord_add, vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    ext k
    show vecMul (fun i => coord (a • x) i) g k = a * vecMul (fun i => coord x i) g k
    simp only [coord_smul, vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  left_inv x := by
    ext k
    show vecMul (vecMul (fun i => coord x i) g) g⁻¹ k = coord x k
    rw [vecMul_vecMul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), vecMul_one]
  right_inv x := by
    ext k
    show vecMul (vecMul (fun i => coord x i) g⁻¹) g k = coord x k
    rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), vecMul_one]
  map_mul' x y := by
    ext k
    have e1 : (fun i => coord (x * y) i) = mulc c' (fun i => coord x i) (fun i => coord y i) := by
      funext m; rw [coord_mul]; rfl
    show vecMul (fun i => coord (x * y) i) g k =
      coord ((TAlg.ofFun (vecMul (fun i => coord x i) g) : TAlg (tbl h c)) *
        TAlg.ofFun (vecMul (fun i => coord y i) g)) k
    rw [coord_mul, e1, vecMul_mulc hb]
    rfl
  map_invol' x := by
    ext k
    show vecMul (fun i => sgn h i * coord x i) g k = sgn h k * vecMul (fun i => coord x i) g k
    simp only [vecMul, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hg i k with e | e
    · have : (sgn h i : K) = sgn h k := by simp only [sgn, e]
      rw [this]; ring
    · rw [e]; ring

/-- **`𝔖𝔱𝔯` is `𝔾`-stable.** -/
theorem Str_orbit {h : ℕ} {S : Set (SC K)} (hS : S ⊆ Str h) : orbit h S ⊆ Str h := by
  rintro c' ⟨c, hc, g, hg, hdet, hb⟩
  exact (isoOfBasis h hg hdet hb).isStructurableNU_iff.2 (hS hc)

/-- The closure of the orbit of structurable algebras consists of structurable algebras. -/
theorem closure_orbit_subset_Str {h : ℕ} {S : Set (SC K)} (hS : S ⊆ Str h) :
    closure (orbit h S) ⊆ Str h :=
  closure_minimal (Str_orbit hS) (isClosed_Str h)

lemma sgn_ne_zero (h : ℕ) (i : Fin 3) : (sgn h i : K) ≠ 0 := by
  unfold sgn; split_ifs <;> norm_num

lemma sgn_neg {h : ℕ} {i a : Fin 3} (e : ¬((i : ℕ) < h ↔ (a : ℕ) < h)) :
    (sgn h i : K) = -sgn h a := by
  unfold sgn
  by_cases hi : (i : ℕ) < h <;> by_cases ha : (a : ℕ) < h
  · exact absurd (iff_of_true hi ha) e
  · rw [if_pos hi, if_neg ha, neg_neg]
  · rw [if_neg hi, if_pos ha]
  · exact absurd (iff_of_false hi ha) e

omit [CharZero K] in
lemma coord_e_mul_e {n : ℕ} (t : Table K n) (i j k : Fin n) :
    coord (e i * e j : TAlg t) k = t.c i j k := by
  rw [coord_mul, Finset.sum_eq_single i, Finset.sum_eq_single j] <;> intros <;> simp_all [coord_e]

/-- **An isomorphism of algebras with involution is a block change of basis.** -/
theorem mem_orbit_of_iso (h : ℕ) {c : SC K} {t : Table K 3} (hs : ∀ i, t.s i = sgn h i)
    (φ : InvIsoNU (TAlg.sig (tbl h c)) (TAlg.sig t)) : c ∈ orbit h {t.c} := by
  let g : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i a => coord (φ.toLinearEquiv (e i)) a
  let g' : Matrix (Fin 3) (Fin 3) K := Matrix.of fun a m => coord (φ.toLinearEquiv.symm (e a)) m
  have hphi : ∀ v : TAlg (tbl h c),
      φ.toLinearEquiv v = ∑ k, coord v k • φ.toLinearEquiv (e k) := fun v => by
    conv_lhs => rw [expand v]
    rw [map_sum]
    simp only [map_smul]
  have hgg : g * g' = 1 := by
    ext i m
    simp only [g, g', Matrix.mul_apply, Matrix.of_apply]
    have h1 : φ.toLinearEquiv.symm (φ.toLinearEquiv (e i)) = e i := φ.toLinearEquiv.symm_apply_apply _
    rw [expand (φ.toLinearEquiv (e i)), map_sum] at h1
    have h2 := congrArg (fun v => coord v m) h1
    simp only [map_smul, coord_finsum, coord_smul, coord_e] at h2
    rw [h2]
    rcases eq_or_ne i m with rfl | hne
    · simp
    · simp [hne, hne.symm]
  have hdet : g.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hgg
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  have hblk : IsBlock h g := fun i a => by
    by_cases e0 : ((i : ℕ) < h ↔ (a : ℕ) < h)
    · exact Or.inl e0
    · right
      have h1 := congrArg (fun v => coord v a) (φ.map_invol' (e i))
      have hsig : TAlg.sig (tbl h c) (e i) = (sgn h i : K) • e i := by
        ext m
        by_cases hm : m = i
        · subst hm; rw [coord_sig, coord_smul]; rfl
        · rw [coord_sig, coord_smul, coord_e, if_neg hm]; simp
      simp only [hsig, map_smul, coord_smul, coord_sig, hs, sgn_neg e0] at h1
      have h3 : (2 * sgn h a) * coord (φ.toLinearEquiv (e i)) a = 0 := by linear_combination -h1
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero two_ne_zero (sgn_ne_zero h a))
      · exact h4
  have hb : InBasis t.c g c := fun i j m => by
    have h1 := congrArg (fun v => coord v m) (φ.map_mul' (e i) (e j))
    rw [coord_mul, hphi (e i * e j), coord_finsum] at h1
    simp only [coord_smul] at h1
    have hee : ∀ k, coord (e i * e j : TAlg (tbl h c)) k = c i j k := fun k =>
      coord_e_mul_e _ i j k
    simp only [hee] at h1
    show ∑ a, ∑ b, coord (φ.toLinearEquiv (e i)) a * coord (φ.toLinearEquiv (e j)) b * t.c a b m =
      ∑ k, c i j k * coord (φ.toLinearEquiv (e k)) m
    exact h1.symm
  exact ⟨t.c, rfl, g, hblk, hdet, hb⟩

/-! ## The tables of Theorem 24 are the structure constants `T21`, `T12`, `A19` -/

/-- The rows of Theorem 24 of type `(2,1)`, in the order of `T21`. -/
def rowOf21 : Fin 24 → Row3 := ![ROWS21]

/-- The rows of Theorem 24 of type `(1,2)`, in the order of `T12`. -/
def rowOf12 : Fin 10 → Row3 := ![ROWS12]

lemma rowOf21_spec (j : Fin 24) : (rowOf21 j).spec.h = 2 := by fin_cases j <;> rfl
lemma rowOf12_spec (j : Fin 10) : (rowOf12 j).spec.h = 1 := by fin_cases j <;> rfl

lemma rowOf21_surj : ∀ r : Row3, r.h = 2 → ∃ j, rowOf21 j = r := by decide
lemma rowOf12_surj : ∀ r : Row3, r.h = 1 → ∃ j, rowOf12 j = r := by decide
lemma spec_h : ∀ r : Row3, r.spec.h = r.h := by decide
'''

TAIL = r'''
theorem tab21 (j : Fin 24) : ((rowOf21 j).spec.tableK K).c = T21 j := by
  fin_cases j
  exacts [TAB21]

theorem tab12 (j : Fin 10) : ((rowOf12 j).spec.tableK K).c = T12 j := by
  fin_cases j
  exacts [TAB12]

set_option maxHeartbeats 1000000 in
theorem A19_tab (α : K) : (Paper3.A19 α).c = A19 K α := by
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Paper3.A19, A19]

lemma tableK_eq_tbl (r : Row3) {c : SC K} (hc : (r.spec.tableK K).c = c) :
    r.spec.tableK K = tbl r.spec.h c :=
  table_ext hc (funext fun i => Spec3.tableK_s _ K i)

/-! ## The rows lie in `𝔖𝔱𝔯` -/

variable [IsAlgClosed K]

theorem T21_mem_Str (j : Fin 24) : T21 (K := K) j ∈ Str 2 := by
  obtain ⟨M, cv, R⟩ := Row3.row (K := K) (rowOf21 j)
  have e := tableK_eq_tbl (rowOf21 j) (tab21 (K := K) j)
  rw [rowOf21_spec j] at e
  have h1 : IsStructurableNU (K := K) (TAlg.sig (tbl 2 (T21 (K := K) j))) := by rw [← e]; exact R.1
  exact h1

theorem T12_mem_Str (j : Fin 10) : T12 (K := K) j ∈ Str 1 := by
  obtain ⟨M, cv, R⟩ := Row3.row (K := K) (rowOf12 j)
  have e := tableK_eq_tbl (rowOf12 j) (tab12 (K := K) j)
  rw [rowOf12_spec j] at e
  have h1 : IsStructurableNU (K := K) (TAlg.sig (tbl 1 (T12 (K := K) j))) := by rw [← e]; exact R.1
  exact h1

theorem A19_mem_Str (α : K) : A19 K α ∈ Str 2 := by
  have e : Paper3.A19 α = tbl 2 (A19 K α) := table_ext (A19_tab α) rfl
  have h1 : IsStructurableNU (K := K) (TAlg.sig (tbl 2 (A19 K α))) := by
    rw [← e]; exact (Paper3.A19_thm24 α).1
  exact h1

/-! ## Covering: Theorem 24 read in structure constants -/

/-- **Every point of `𝔖𝔱𝔯_(h,3-h)` is in the orbit of a row of Theorem 24 or of `𝔄₁₉^α`**
(Theorem 24, which uses Martin's classification [37] through Theorem 7). -/
theorem Str_cover (hM : MartinHyp K) {h : ℕ} (hh : h ≤ 3) {c : SC K} (hc : c ∈ Str h) :
    (∃ r : Row3, r.h = h ∧ c ∈ orbit h {(r.spec.tableK K).c}) ∨
      ∃ α : K, h = 2 ∧ c ∈ orbit 2 {A19 K α} := by
  have : FiniteDimensional K (TAlg (tbl h c)) := inferInstanceAs (FiniteDimensional K (Fin 3 → K))
  have hA : finrank K (TAlg (tbl h c)) = 3 := Module.finrank_fin_fun K
  have ht : type (TAlg.sig (tbl h c)) = (h, 3 - h) := TAlg.type_diag (fun i => rfl) two_ne_zero hh
  rcases thm24_exists hM hA hc with ⟨r, ⟨ψ⟩⟩ | ⟨α, ⟨ψ⟩⟩
  · have e := (ofNU ψ).type_eq
    rw [ht, Row3.type] at e
    have hr : r.h = h := (Prod.mk.inj e).1.symm
    refine Or.inl ⟨r, hr, mem_orbit_of_iso h (fun i => ?_) ψ⟩
    rw [Spec3.tableK_s, spec_h, hr]; rfl
  · have e := (ofNU ψ).type_eq
    rw [ht, TAlg.type_diag (t := Paper3.A19 α) (h := 2) (fun i => rfl) two_ne_zero (by norm_num)] at e
    have h2 : h = 2 := (Prod.mk.inj e).1
    subst h2
    refine Or.inr ⟨α, rfl, ?_⟩
    have := mem_orbit_of_iso 2 (t := Paper3.A19 α) (fun i => rfl) ψ
    rwa [A19_tab] at this

/-- **`𝔖𝔱𝔯_(2,1)` is covered by the orbits of `T21 j` and of the family `𝔄₁₉^α`.** -/
theorem Str21_cover (hM : MartinHyp K) {c : SC K} (hc : c ∈ Str 2) :
    (∃ j : Fin 24, c ∈ orbit 2 {T21 j}) ∨ ∃ α : K, c ∈ orbit 2 {A19 K α} := by
  rcases Str_cover hM (by norm_num) hc with ⟨r, hr, hcr⟩ | ⟨α, -, hα⟩
  · obtain ⟨j, rfl⟩ := rowOf21_surj r hr
    exact Or.inl ⟨j, by rwa [tab21] at hcr⟩
  · exact Or.inr ⟨α, hα⟩

/-- **`𝔖𝔱𝔯_(1,2)` is covered by the orbits of `T12 j`.** -/
theorem Str12_cover (hM : MartinHyp K) {c : SC K} (hc : c ∈ Str 1) :
    ∃ j : Fin 10, c ∈ orbit 1 {T12 j} := by
  rcases Str_cover hM (by norm_num) hc with ⟨r, hr, hcr⟩ | ⟨α, h2, -⟩
  · obtain ⟨j, rfl⟩ := rowOf12_surj r hr
    exact ⟨j, by rwa [tab12] at hcr⟩
  · exact absurd h2 (by norm_num)

end Structurable.Deg
'''


def tab_lemma(row, T, idx, spec):
    return f'''
set_option maxHeartbeats 1000000 in
lemma tab_{row} : (Row3.{row}.spec.tableK K).c = {T} {idx} := by
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp (config := {{decide := true}}) [Spec3.tableK, Table.map, Spec3.table, Row3.spec,
      Paper3.{row}_spec, {T}, {row}]
'''

body = HEAD.replace("ROWS21", ", ".join("." + r for r in rows21)).replace(
    "ROWS12", ", ".join("." + r for r in rows12))
for i, r in enumerate(rows21):
    body += tab_lemma(r, "T21", i, r)
for i, r in enumerate(rows12):
    body += tab_lemma(r, "T12", i, r)
body += TAIL.replace("TAB21", ", ".join("tab_" + r for r in rows21)).replace(
    "TAB12", ", ".join("tab_" + r for r in rows12))
open(out, "w", encoding="utf-8", newline="\n").write(body)
print("written", out)
