import TetraStereo.Combinatorics.UniversalMolClarXYZBalance

/-! # The number of north edges is a boundary invariant -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {P Q : Drawing E}
  {i j : I} {T : Finset I} {z : Bits I}

theorem altitude (c : Chart E) (P : Drawing E) :
    ((poles c P).card : ℤ) = (∑ j, (c.L j).2) - ∑ i, (c.R i).2 := by
  rw [←Equiv.sum_comp P.val (fun j => (c.L j).2),←sum_sub_distrib]
  have t : ((poles c P).card : ℤ) = ∑ _ ∈ poles c P, (1:ℤ) := by simp
  rw [t,poles,sum_filter]
  apply sum_congr rfl
  intro i _
  split
  next e => rw [e];simp [north]
  next e =>
    rcases around (c.near _ _ (P.property i)) with h|h|h
    · simp [h]
    · simp [h,east]
    exact (e h).elim

theorem conserved (c : Chart E) (P Q : Drawing E) : (poles c P).card = (poles c Q).card :=
  Int.ofNat_inj.mp ((altitude c P).trans (altitude c Q).symm)

theorem same_anchor (c : Chart E) (P Q : Drawing E) :
    size c P (anchor I) = size c Q (anchor I) := by
  have w := anchor_weight c P
  rw [conserved c P Q,←anchor_weight c Q] at w
  have k := mul_left_cancel₀ (by positivity : (4:ℝ)^Fintype.card I ≠ 0) w
  simpa only [Real.sqrt_sq (show 0 ≤ size c P (anchor I) from norm_nonneg _),
    Real.sqrt_sq (show 0 ≤ size c Q (anchor I) from norm_nonneg _)] using congrArg Real.sqrt k

theorem common (p : interference c P Q z ≠ 0) : size c P z = size c Q z := by
  have n : ‖interference c P Q z‖ ≠ 0 := norm_ne_zero_iff.mpr p
  rw [interference,norm_mul,Complex.norm_conj] at n
  change size c P z * size c Q z ≠ 0 at n
  rw [light c P z,light c Q z,same_anchor c P Q] at n ⊢
  split_ifs at * <;> simp_all

theorem even_distance (c : Chart E) (P Q : Drawing E) :
    distance c P Q = 2 * ((poles c P ∪ poles c Q).card - (poles c P).card) := by
  have h := metric_count c P Q
  rw [conserved c Q P] at h
  omega

assert_kernel_only altitude
assert_kernel_only common
assert_kernel_only even_distance
end
end TetraStereo.Clar.XYZ
