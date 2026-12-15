import TetraStereo.Combinatorics.UniversalChoiceStressRows

/-!
# Converting per-edge squared-length errors to a site error bound

The signed sum cancels on the nominal table. Each error interval is
scaled by the absolute weight even if that edge has negative stress.
No independence of the measurement errors is assumed.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Stress

open scoped InnerProductSpace

variable {I E J : Type} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype E] {w : E → ℚ} {edges : E → I × I}
  {nominal : E → ℚ} {δ : E → ℝ} {p : I → V}

omit [InnerProductSpace ℝ V] in
theorem interval_total (cancel : ∑ e, w e * nominal e = 0)
    (bounds : ∀ e, |‖p (edges e).1 - p (edges e).2‖^2 - (nominal e:ℝ)| ≤ δ e) :
    total w edges p ≤ ∑ e, |(w e:ℝ)| * δ e := by
  have z : ∑ e, (w e:ℝ) * (nominal e:ℝ) = 0 := by exact_mod_cast cancel
  calc
    total w edges p =
        ∑ e, (w e:ℝ) * (‖p (edges e).1 - p (edges e).2‖^2 - (nominal e:ℝ)) := by
      simp only [mul_sub,Finset.sum_sub_distrib,z,sub_zero,total]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro e _
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (bounds e) (abs_nonneg _)

variable [Fintype I] [DecidableEq I] [Fintype J] {d : J → ℚ} {u : J → I → ℚ}

theorem reconstruction_error (h : check w edges d u = true)
    (cancel : ∑ e, w e * nominal e = 0)
    (bounds : ∀ e, |‖p (edges e).1 - p (edges e).2‖^2 - (nominal e:ℝ)| ≤ δ e)
    {i : I} {r : I → ℚ} (j : J) (row : u j = pivotRow i r) :
    ‖p i - read r p‖^2 ≤ (∑ e, |(w e:ℝ)| * δ e) / (d j:ℝ) := by
  rw [← read_pivot,← row]
  exact residual h (interval_total cancel bounds) j

assert_kernel_only interval_total
assert_kernel_only reconstruction_error

end TetraStereo.Combinatorics.Universal.Choice.Stress
