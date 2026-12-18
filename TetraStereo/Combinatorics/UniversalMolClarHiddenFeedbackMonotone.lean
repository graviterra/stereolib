import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackGarble
import TetraStereo.Combinatorics.UniversalMolClarHiddenRootRate

/-! # Common mass and classical affinity increase under stochastic postprocessing -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

theorem Garble.common {K U : Type*} [Fintype K] [Fintype U]
    {P Q : K → ℝ} {A B : U → ℝ} (g : Garble P Q A B) :
    (∑ z, min (P z) (Q z)) ≤ ∑ v, min (A v) (B v) := by
  obtain ⟨F,f,a,b⟩ := g
  calc
    _ = ∑ v, ∑ z, min (P z) (Q z) * F z v := by
      rw [sum_comm]
      exact sum_congr rfl fun z _ => by rw [←Finset.mul_sum,(f z).2,mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun v _ => ?_
      rw [a,b]
      exact le_min
        (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (min_le_left _ _) ((f z).1 v))
        (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (min_le_right _ _) ((f z).1 v))

theorem Garble.root {K U : Type*} [Fintype K] [Fintype U]
    {P Q : K → ℝ} {A B : U → ℝ} (g : Garble P Q A B)
    (p : ∀ z, 0 ≤ P z) (q : ∀ z, 0 ≤ Q z) :
    Hidden.affinity P Q ≤ Hidden.affinity A B := by
  obtain ⟨F,f,a,b⟩ := g
  calc
    _ = ∑ v, ∑ z, Real.sqrt (P z) * Real.sqrt (Q z) * F z v := by
      rw [sum_comm]
      exact sum_congr rfl fun z _ => by rw [←Finset.mul_sum,(f z).2,mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun v _ => ?_
      rw [a,b]
      have t := coarse univ (fun z => P z * F z v) (fun z => Q z * F z v)
        (fun z => mul_nonneg (p z) ((f z).1 v)) (fun z => mul_nonneg (q z) ((f z).1 v))
      simp only [loss,sum_sub_distrib,←sum_div,sum_add_distrib,sub_le_sub_iff_left] at t
      refine le_trans (le_of_eq ?_) t
      refine sum_congr rfl fun z _ => ?_
      rw [Real.sqrt_mul (p z),Real.sqrt_mul (q z),mul_mul_mul_comm (Real.sqrt (P z)),
        Real.mul_self_sqrt ((f z).1 v)]

theorem trials_affinity (r : Bool) (n : ℕ) :
    Hidden.affinity (fun c : Fin n → Bool => Hidden.trials r false c)
      (fun c => Hidden.trials r true c) = Hidden.rate (paletteMode r)^n := by
  rw [←sqrt_total]
  refine sum_congr rfl fun c _ => ?_
  dsimp only
  rw [trials_ratio,Real.sqrt_mul (ratioWord_pos _ _).le,mul_assoc,
    Real.mul_self_sqrt (trial_pos _ _ _).le]

assert_kernel_only Garble.common
assert_kernel_only Garble.root
assert_kernel_only trials_affinity

end
end TetraStereo.Clar.Hidden
