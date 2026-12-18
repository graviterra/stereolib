import TetraStereo.Combinatorics.UniversalMolClarSixFrameDescent

/-! # Counting distinct erased positions and their conjugates
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {S : Finset ℂ} {P : ℂ[X]}

def doubled (S : Finset ℂ) := S ∪ S.image (starRingEnd ℂ)

theorem Above.disjoint (h : Above S) : Disjoint S (S.image (starRingEnd ℂ)) := by
  apply disjoint_left.mpr
  intro z p q
  obtain ⟨w,u,rfl⟩ := mem_image.mp q
  have v := h _ p
  rw [Complex.conj_im] at v
  linarith [h _ u]

theorem Above.card (h : Above S) : (doubled S).card = 2*S.card := by
  rw [doubled,card_union_of_disjoint h.disjoint,card_image_of_injective _ (starRingEnd ℂ).injective,
    two_mul]

theorem Above.zero (h : Above S) : (0 : ℂ) ∉ doubled S := by
  have m : (0 : ℂ) ∉ S := fun e => (lt_irrefl (0:ℝ)) (h _ e)
  simp [doubled,m]

theorem zero_polynomial (h : P.natDegree < S.card) (e : ∀ z ∈ S, P.eval z = 0) : P = 0 :=
  P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (@Subtype.val_injective ℂ (· ∈ S))
    (fun j => e _ j.property) (by rw [Fintype.card_coe];exact h)

theorem Paired.cost (h : Paired P) (p : P ≠ 0) (u : Above S)
    (v : ∀ z ∈ S, P.eval z = 0) : 2*S.card ≤ P.natDegree := by
  rw [←u.card]
  by_contra! e
  apply p
  apply zero_polynomial e
  intro z m
  rcases mem_union.mp m with k|k
  · exact v _ k
  obtain ⟨a,b,rfl⟩ := mem_image.mp k
  exact h _ (v _ b)

assert_kernel_only Paired.cost
end
end TetraStereo.Clar.Six.Frame
