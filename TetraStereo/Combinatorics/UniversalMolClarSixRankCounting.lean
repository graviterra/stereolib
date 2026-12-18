import TetraStereo.Combinatorics.UniversalMolClarSixRankGeneric

/-! # One block must stay generic over every low-cost signal
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Frame

variable {I J : Type*} [Fintype I] [Fintype J] {B S U : Finset ℂ} {z : I × J → ℝ}

def slot (z : I × J → ℝ) (i : I) := fun j => z (i,j)

theorem unused_block (g : Generic B z) (b : B ⊆ S) (u : Covers U S)
    (p : U.card < B.card + Fintype.card I) :
    ∃ i, AlgebraicIndependent (rational S) (asComplex (slot z i)) := by
  by_contra! n
  choose T d c using fun i => reduced (n i)
  let W := univ.biUnion T
  let V := U ∪ W
  have m : Covers V S := u.mono subset_union_left
  have e : Covers V (entries (asComplex z)) := by
    intro y h
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp h
    have k : T i ⊆ V := fun a b => mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,b⟩)
    exact ((c i).trans (m.union (covers_of_subset k))) _ (entry _ j)
  have h := over_card g.1 (((covers_of_subset b).trans m).union e)
  rw [g.2,Fintype.card_prod] at h
  have t : W.card + Fintype.card I ≤ Fintype.card I * Fintype.card J := by
    have r := sum_le_sum (s := (univ : Finset I))
      (f := fun i => (T i).card + 1) (g := fun _ => Fintype.card J)
      (fun i _ => d i)
    rw [sum_add_distrib,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul,mul_one] at r
    exact (Nat.add_le_add_right (card_biUnion_le) _).trans r
  have a : V.card ≤ U.card + W.card := card_union_le _ _
  omega

assert_kernel_only unused_block
end
end TetraStereo.Clar.Six.Rank
