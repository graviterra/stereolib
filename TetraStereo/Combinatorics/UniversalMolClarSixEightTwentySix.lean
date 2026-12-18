import TetraStereo.Combinatorics.UniversalMolClarSixEightMoment

/-! # Twenty-six rank-one measurements in complex dimension eight
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {m n t : ℕ} {S : Finset ℂ}

def anchors (m : ℕ) := univ.image fun i : Fin (2*m+1) => base i

theorem anchor_count (m : ℕ) : (anchors m).card = 2*m+1 := by
  have u : Function.Injective (fun i : Fin (2*m+1) => base i) :=
    fun _ _ e => point_inj _ (Complex.ofReal_injective e)
  rw [anchors,card_image_of_injective _ u,card_univ,Fintype.card_fin]

theorem anchor_disjoint (h : Above S) : Disjoint (anchors m) S := by
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  have p := h _ b
  simp [base] at p

def HasMoments (n t : ℕ) := ∃ Z : Fin t → ℂ, Function.Injective Z ∧
  Recovers (fun i => moment n (Z i))

theorem Robust.moments (h : Robust m S) (q : 2 ≤ m) :
    HasMoments (m+1) (4*(m+1)-6) := by
  let A := anchors m ∪ S
  have p : Fintype.card A = 4*(m+1)-6 := by
    rw [Fintype.card_coe,show A = anchors m ∪ S from rfl,
      card_union_of_disjoint (anchor_disjoint h.above),anchor_count,h.size]
    omega
  let e := (Fintype.equivFinOfCardEq p).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  intro x y b
  have u (z : ℂ) (a : z ∈ A) : Complex.normSq (innerValue (moment (m+1) z) x) =
      Complex.normSq (innerValue (moment (m+1) z) y) := by
    simpa using b (e.symm ⟨z,a⟩)
  exact Eight.moments h.flex (fun j =>
    u _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))) fun _ a =>
      u _ (mem_union_right _ a)

theorem moment_tower (l : ℕ) :
    HasMoments (7*2^l+1) (4*(7*2^l+1)-6) := by
  obtain ⟨S,h⟩ := tower l
  exact h.moments ((show 2 ≤ 7 by decide).trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem twenty_six : HasMoments 8 26 := moment_tower 0

theorem rank_one : ∃ V : Fin 26 → Fin 8 → ℂ, ∀ x y : Fin 8 → ℂ,
    (∀ i, Complex.normSq (∑ j, conj (V i j) * x j) =
      Complex.normSq (∑ j, conj (V i j) * y j)) →
      ∃ c : ℂ, Complex.normSq c = 1 ∧ x = c • y := by
  obtain ⟨Z,_,p⟩ := twenty_six
  exact ⟨fun i => moment 8 (Z i),p⟩

assert_kernel_only moment_tower
assert_kernel_only twenty_six
assert_kernel_only rank_one
end
end TetraStereo.Clar.Six.Eight
