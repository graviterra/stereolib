import TetraStereo.Combinatorics.UniversalMolClarXYZCounting

/-! # Classical affinity is a Hamming kernel in the north-edge coordinates -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {P Q : Drawing E}
  {i j : I} {T : Finset I} {z : Bits I}

theorem affinity_link (c : Chart E) (P Q : Drawing E) :
    2 ^ (poles c P ∪ poles c Q).card * affinity c P Q =
    4 ^ Fintype.card I * (size c P (anchor I) * size c Q (anchor I)) := by
  have avail : available c (poles c P ∪ poles c Q) := by
    intro i h
    exact (mem_union.mp h).elim (ready c P i) (ready c Q i)
  rw [←ways_formula avail,mul_assoc]
  apply congrArg (_ * ·)
  rw [ways,sum_mul,affinity]
  apply sum_congr rfl
  intro z _
  rw [light c P z,light c Q z,flag,bright_union]
  split_ifs <;> simp_all

theorem anchor_weight (c : Chart E) (P : Drawing E) :
    4 ^ Fintype.card I * (size c P (anchor I))^2 = 2 ^ (poles c P).card := by
  have k := affinity_link c P P
  have g : affinity c P P = 1 := by simpa only [affinity,sq] using total_size c P
  rw [union_idempotent,g,mul_one,←sq] at k
  exact k.symm

def distance (c : Chart E) (P Q : Drawing E) :=
  ((poles c P ∪ poles c Q) \ (poles c P ∩ poles c Q)).card

theorem metric_count (c : Chart E) (P Q : Drawing E) : (poles c P).card + (poles c Q).card +
    distance c P Q = (poles c P ∪ poles c Q).card * 2 := by
  have s : poles c P ∩ poles c Q ⊆ poles c P ∪ poles c Q :=
    inter_subset_left.trans subset_union_left
  have k := card_sdiff_add_card_eq_card s
  have m := card_union_add_card_inter (poles c P) (poles c Q)
  unfold distance
  omega

theorem affinity_exact (c : Chart E) (P Q : Drawing E) :
    2 ^ distance c P Q * (affinity c P Q)^2 = 1 := by
  apply mul_left_cancel₀ (show (2:ℝ) ^ ((poles c P).card + (poles c Q).card) ≠ 0 by positivity)
  rw [←mul_assoc,←pow_add,metric_count,pow_mul,←mul_pow,affinity_link,mul_one,pow_add,
    ←anchor_weight c P,←anchor_weight c Q]
  ring

assert_kernel_only anchor_weight
assert_kernel_only affinity_exact
end
end TetraStereo.Clar.XYZ
