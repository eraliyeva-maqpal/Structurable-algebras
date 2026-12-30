"""Writes Structurable/Section2Thm7.lean: Theorem 7 (`main`), completeness and uniqueness."""
import os

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')


def mem_lemma(name, lst, names, doc):
    out = [f'/-- {doc} -/',
           f'theorem {name} : ∀ S ∈ {lst}, ∃ a : Paper.Alg, a.spec = S := by',
           '  intro S hS',
           f'  simp only [{lst}, List.mem_cons, List.not_mem_nil, or_false] at hS',
           '  rcases hS with ' + ' | '.join(['rfl'] * len(names))]
    for n in names:
        out.append(f'  · exact ⟨.{n}, rfl⟩')
    out.append('')
    return '\n'.join(out)


J = [f'J{i:02d}' for i in range(1, 17)]
A = [f'A{i:02d}' for i in range(1, 25) if i != 14]
B = [f'B{i:02d}' for i in range(1, 14)]
S = [f'S{i:02d}' for i in range(1, 6)]

txt = f'''import Structurable.Section2Thm11
import Structurable.Section2Thm12
import Structurable.Section2Thm15
import Structurable.Section2Rem9
import Structurable.Section3Main

set_option linter.style.longLine false

/-!
# Theorem 7 (`main`): the classification

* `thm7_exists` — every `4`-dimensional unital structurable algebra over an algebraically closed
  field of characteristic `0` is isomorphic to one of the algebras of the table of Theorem 7
  (`Paper.Alg`) or to some `A₁₄^α`. Types `(1,3)`, `(2,2)`, `(3,1)`: Theorems 11, 12, 15
  (proved). Type `(4,0)`: Remark 9 (proved: the involution is the identity and the algebra is a
  Jordan algebra) and **Martin's classification of `4`-dimensional unital Jordan algebras [37]**,
  which the paper cites; here it is the explicit hypothesis `MartinHyp K`.
* `thm7_unique` — the algebra of the list is unique (Theorem 16, proved).
* `thm7` — both together; the rows themselves are structurable of the stated type
  (`Paper.*_row`, `A14_row`).
-/

namespace Structurable

open Module TAlg

/-- The Jordan algebras `J₀₁, …, J₁₆`. -/
def L40 : List Spec := [{", ".join("Paper." + n for n in J)}]

/-- **Martin's classification [37]** (cited in the paper; a hypothesis here): every unital
Jordan algebra of dimension `4` over `K` (given by a multiplication table with unit `e₀`; the
involution is the identity) is isomorphic to one of `J₀₁, …, J₁₆`. -/
def MartinHyp (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ t : Table K 4, (∀ i, t.s i = 1) →
    (∀ (i : Fin 4) j k, (i : ℕ) = 0 → t.c i j k = if j = k then 1 else 0) →
    (∀ i (j : Fin 4) k, (j : ℕ) = 0 → t.c i j k = if i = k then 1 else 0) →
    (∀ x y : TAlg t, x * y = y * x) →
    (∀ x y : TAlg t, (x * x) * (x * y) = x * ((x * x) * y)) →
    ∃ S ∈ L40, Nonempty (IsoInv (sig t) (sig (S.tableK K)))

{mem_lemma("mem_L40", "L40", J, "Every algebra of `L40` is in the table.")}
{mem_lemma("mem_L13", "Th13C.L13", S, "Every algebra of `L13` is in the table.")}
{mem_lemma("mem_B22", "Th22C.B22", B, "Every algebra of `B22` is in the table.")}
{mem_lemma("mem_L31", "Th31C.L31", A, "Every algebra of `L31` is in the table.")}
variable {{K : Type*}} [Field K] [CharZero K]

variable [IsAlgClosed K]

/-- **Theorem 7, completeness.** -/
theorem thm7_exists (hM : MartinHyp K) {{A : Type*}} [NonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hA : finrank K A = 4) {{σ : A →ₗ[K] A}} (hS : IsStructurable σ) :
    (∃ a : Paper.Alg, Nonempty (IsoInv σ (sig (a.spec.tableK K)))) ∨
      ∃ α : K, Nonempty (IsoInv σ (sig (A14 α))) := by
  haveI : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hsum := finrank_herm_add_finrank_skew hS.1
  rw [hA] at hsum
  have h1 : (1 : A) ≠ 0 := by
    intro h10
    have : ∀ x : A, x = 0 := fun x => by rw [← mul_one x, h10, mul_zero]
    have : finrank K A = 0 := by
      rw [finrank_eq_zero_iff]
      intro x; exact ⟨1, one_ne_zero, by rw [this (1 • x)]⟩
    omega
  have hpos : 0 < finrank K (herm σ) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨1, one_mem_herm hS.1⟩, fun h => h1 (congrArg Subtype.val h)⟩
  have hty : ∀ h, finrank K (herm σ) = h → type σ = (h, 4 - h) := by
    intro h hh
    simp only [type, Prod.mk.injEq]
    omega
  have hle : finrank K (herm σ) ≤ 4 := by omega
  obtain h | h | h | h : finrank K (herm σ) = 1 ∨ finrank K (herm σ) = 2 ∨
      finrank K (herm σ) = 3 ∨ finrank K (herm σ) = 4 := by omega
  · obtain ⟨S, hS', ψ⟩ := thm11 hA hS (hty 1 h)
    obtain ⟨a, rfl⟩ := mem_L13 S hS'
    exact Or.inl ⟨a, ψ⟩
  · obtain ⟨S, hS', ψ⟩ := thm12 hA hS (hty 2 h)
    obtain ⟨a, rfl⟩ := mem_B22 S hS'
    exact Or.inl ⟨a, ψ⟩
  · rcases thm15 hA hS (hty 3 h) with ⟨S, hS', ψ⟩ | ⟨α, ψ⟩
    · obtain ⟨a, rfl⟩ := mem_L31 S hS'
      exact Or.inl ⟨a, ψ⟩
    · exact Or.inr ⟨α, ψ⟩
  · obtain ⟨t, hs, hl, hr, ⟨φ⟩⟩ := exists_iso_table hS.1 hA h (by norm_num) h1
    have hs1 : ∀ i, t.s i = 1 := fun i => by rw [hs i]; simp [i.isLt]
    have hid : σ = LinearMap.id := by
      have htop : herm σ = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h, hA])
      ext x
      have hx : x ∈ herm σ := htop ▸ Submodule.mem_top
      simpa using hx
    have hcA := comm_of_id hS.1 hid
    have hjA := jordan_of_id hS hid
    have hc : ∀ x y : TAlg t, x * y = y * x := fun x y => by
      obtain ⟨a, rfl⟩ := φ.toLinearEquiv.surjective x
      obtain ⟨b, rfl⟩ := φ.toLinearEquiv.surjective y
      rw [← φ.map_mul', ← φ.map_mul', hcA]
    have hj : ∀ x y : TAlg t, (x * x) * (x * y) = x * ((x * x) * y) := fun x y => by
      obtain ⟨a, rfl⟩ := φ.toLinearEquiv.surjective x
      obtain ⟨b, rfl⟩ := φ.toLinearEquiv.surjective y
      simp only [← φ.map_mul']
      rw [hjA]
    obtain ⟨S, hS', ⟨ψ⟩⟩ := hM t hs1 hl hr hc hj
    obtain ⟨a, rfl⟩ := mem_L40 S hS'
    exact Or.inl ⟨a, ⟨φ.trans ψ⟩⟩

omit [IsAlgClosed K] in
/-- **Theorem 7, uniqueness** (Theorem 16). -/
theorem thm7_unique {{A : Type*}} [NonAssocRing A] [Module K A] {{σ : A →ₗ[K] A}} :
    (∀ a b : Paper.Alg, Nonempty (IsoInv σ (sig (a.spec.tableK K))) →
      Nonempty (IsoInv σ (sig (b.spec.tableK K))) → a = b) ∧
    (∀ α β : K, Nonempty (IsoInv σ (sig (A14 α))) → Nonempty (IsoInv σ (sig (A14 β))) → α = β) ∧
    (∀ (a : Paper.Alg) (α : K), Nonempty (IsoInv σ (sig (a.spec.tableK K))) →
      ¬ Nonempty (IsoInv σ (sig (A14 α)))) := by
  obtain ⟨h1, h2, h3⟩ := Paper.thm16 K
  refine ⟨fun a b ⟨φ⟩ ⟨ψ⟩ => ?_, fun α β ⟨φ⟩ ⟨ψ⟩ => (h3 α β).1 ⟨φ.symm.trans ψ⟩,
    fun a α ⟨φ⟩ ⟨ψ⟩ => (h2 α a).false (ψ.symm.trans φ)⟩
  by_contra hab
  exact (h1 a b hab).false (φ.symm.trans ψ)

/-- **Theorem 7.** Let `K` be an algebraically closed field of characteristic `0` (the paper:
`ℂ`), and assume Martin's classification of `4`-dimensional unital Jordan algebras [37]
(`MartinHyp K`). Then every `4`-dimensional unital structurable algebra over `K` is isomorphic
to exactly one of the algebras `J₀₁–J₁₆`, `A₀₁–A₁₃`, `A₁₄^α`, `A₁₅–A₂₄`, `B₀₁–B₁₃`, `S₀₁–S₀₅`
(and `A₁₄^α ≅ A₁₄^β ⇔ α = β`). -/
theorem thm7 (hM : MartinHyp K) {{A : Type*}} [NonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hA : finrank K A = 4) {{σ : A →ₗ[K] A}} (hS : IsStructurable σ) :
    ((∃ a : Paper.Alg, Nonempty (IsoInv σ (sig (a.spec.tableK K)))) ∨
      ∃ α : K, Nonempty (IsoInv σ (sig (A14 α)))) ∧
    (∀ a b : Paper.Alg, Nonempty (IsoInv σ (sig (a.spec.tableK K))) →
      Nonempty (IsoInv σ (sig (b.spec.tableK K))) → a = b) ∧
    (∀ α β : K, Nonempty (IsoInv σ (sig (A14 α))) → Nonempty (IsoInv σ (sig (A14 β))) → α = β) ∧
    (∀ (a : Paper.Alg) (α : K), Nonempty (IsoInv σ (sig (a.spec.tableK K))) →
      ¬ Nonempty (IsoInv σ (sig (A14 α)))) :=
  ⟨thm7_exists hM hA hS, thm7_unique⟩

end Structurable
'''
open(os.path.join(ROOT, 'Structurable', 'Section2Thm7.lean'), 'w', encoding='utf-8').write(txt)
print('ok')
