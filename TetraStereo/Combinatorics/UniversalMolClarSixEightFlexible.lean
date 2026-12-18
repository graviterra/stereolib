import TetraStereo.Combinatorics.UniversalMolClarSixFramePatch

/-! # Real separation surviving one loss per degree
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {S T : Finset ℂ} {m k : ℕ}

def Flexible (m : ℕ) (S : Finset ℂ) : Prop :=
  ∀ k, ∀ T ⊆ S, k + S.card ≤ m + T.card → RealSection k T

structure Robust (m : ℕ) (S : Finset ℂ) : Prop where
  size : S.card = 2*m-3
  above : Above S
  flex : Flexible m S

theorem down (h : RealSection m S) (p : k ≤ m) : RealSection k S :=
  fun P Q u v => h P Q (u.trans p) (v.trans p)

theorem flexible (a : S.card = 2*m-3) (h : RealSection m S)
    (e : ∀ z ∈ S, RealSection (m-1) (S.erase z))
    (g : ∀ k, ∀ T ⊆ S, 2*k ≤ T.card + 1 → EmptySection k T) : Flexible m S := by
  intro k T b c
  by_cases d : S.card ≤ T.card
  · obtain rfl := eq_of_subset_of_card_le b d
    exact down h (by omega)
  by_cases u : 2*k ≤ T.card + 1
  · exact fun P Q p q _ _ => g k T b u P Q p q
  have t : T ⊂ S := ssubset_iff_of_subset b |>.mpr (by
    by_contra! y
    exact d (card_le_card y))
  obtain ⟨z,i,j⟩ := (ssubset_iff_of_subset b).mp t
  have f : T = S.erase z := by
    apply eq_of_subset_of_card_le (subset_erase.mpr ⟨b,j⟩)
    rw [card_erase_of_mem i]
    omega
  rw [f]
  exact down (e z i) (by omega)

variable {J : Type*}

theorem section_open (m : ℕ) (s : Finset J) :
    IsOpen {Z : J → ℂ | RealSection m (s.image Z)} := by
  let r := fun (Z : J → ℂ) (i : s) => Z i.val
  have o : Continuous r := continuous_pi fun i => continuous_apply i.val
  have a (Z : J → ℂ) : univ.image (r Z) = s.image Z := by
    ext z
    simp [r]
  have e : {Z : J → ℂ | RealSection m (s.image Z)} = r ⁻¹' {Z | Bad m Z}ᶜ := by
    ext Z
    rw [Set.mem_setOf_eq,← a,real_iff]
    rfl
  rw [e]
  exact (closed_bad m s).isOpen_compl.preimage o

assert_kernel_only flexible
assert_kernel_only section_open
end
end TetraStereo.Clar.Six.Eight
