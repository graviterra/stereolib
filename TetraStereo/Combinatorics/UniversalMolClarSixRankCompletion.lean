import TetraStereo.Combinatorics.UniversalMolClarSixRankPerturb

/-! # Conjugate separation removes the last ambiguity, including at zero
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Menu Quantum Inertia
variable {I H K : Type*} [Fintype H]
  {F : (I → ℂ) →ₗ[ℂ] Curve.Vector H} {W : K → Rows H} {x y : I → ℂ}

omit [Fintype H] in
theorem Phase.gram_eq (h : Phase x y) (F : (I → ℂ) →ₗ[ℂ] Curve.Vector H) :
    gram (vector (F x)) = gram (vector (F y)) := by
  obtain ⟨c,t,rfl⟩ := h
  rw [map_smul,Support.phase_gram _ t]

theorem Separates.conjugate (h : Separates F W) (a : RealBasis F) (x : I → ℂ)
    (e : ∀ k, event (W k) (F x) = event (W k) (F (flip x))) :
    gram (vector (F x)) = gram (vector (F (flip x))) := by
  let u : RVec I := fun j => (x j).re
  let v : RVec I := fun j => (x j).im
  have g : gram (vector (F x)) - gram (vector (F (flip x))) =
      Menu.skew (underlying F u) (underlying F v) := by
    rw [show x = wave u v from rfl,show flip (wave u v) = wave u (-v) from rfl,
      real_wave a,real_wave a,map_neg,skew_gram]
  rw [←sub_eq_zero,g]
  by_contra n
  obtain ⟨p,q,c,_,r,d⟩ := Bethe.orthogonalize n
  apply h (wave p q) (wave p (-q))
  · rw [real_wave a,real_wave a,map_neg]
    exact r
  intro k
  rw [←product_score,←product_score,←sub_eq_zero,←map_sub,real_wave a,real_wave a,
    map_neg,skew_gram,d,←g,map_smul,map_sub,product_score,product_score,e,sub_self,smul_zero]

def Complete (F : (I → ℂ) →ₗ[ℂ] Curve.Vector H) (W : K → Rows H) :=
  ∀ x y, RealProducts (F x) (F y) →
    (∀ k, event (W k) (F x) = event (W k) (F y)) →
      gram (vector (F x)) = gram (vector (F y))

variable [Fintype I] [Fintype K]

theorem perturb_complete (a : RealBasis F) (i : Function.Injective F)
    (p : 7*Fintype.card I < 4*Fintype.card K) (s : Separates F W)
    {V : Set (K → Rows H)} (v : IsOpen V) (m : W ∈ V) :
    ∃ Y ∈ V, Complete F Y ∧ ∀ k j b, Y k j b ≠ 0 := by
  obtain ⟨B,b,u,c⟩ := generators (coefficientSet F)
  obtain ⟨Z,g,h,t⟩ := nearby s b v m
  refine ⟨probe Z,t,?_,generic_live g⟩
  intro x y r e
  rcases dichotomy a i p b u c g r e with d|d
  · exact d.gram_eq F
  have q := d.gram_eq F
  refine q.trans (h.conjugate a y ?_).symm
  intro k
  rw [← e,←product_score,←product_score,q]

assert_kernel_only perturb_complete
end
end TetraStereo.Clar.Six.Rank
