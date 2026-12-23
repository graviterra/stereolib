import TetraStereo.Engine.RingRotorSplitMatrixRotPerturb

/-! # Explicit force threshold uniform in every angle and in time -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}
    {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L) {μ : Measure (Bath (Fin 2))} {p b : ℝ}

namespace Panel
variable (D : Panel)

variable {h : ℝ}
    (hh : 0 < h)
    (h₀ : ∀ v, S.R 0 v = v)
    (hB : ∀ n v, (S.B n).symm v = h⁻¹ • (v + S.R n v))


include H hh h₀ hB

theorem weak_force {k : ℝ} (hk : 0 ≤ k) (hs : k < (3+ρ)/h)
    (hf : ∀ n x y, ‖force S n x - force S n y‖ ≤ k * ‖x-y‖) :
    ∃ C, Regular S C := by
  let A := (3+ρ)/h
  let B := (ρ⁻¹+3)/h
  have hb : 0 < B := by have := H.positive; unfold B; positivity
  have ha : 0 < A-k := sub_pos.mpr hs
  have hρ := H.positive
  have h₁ (n) (v) : A * ‖v‖ ≤ ‖h⁻¹ • stiff H n v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    simpa only [A,div_eq_inv_mul,← mul_assoc] using
      mul_le_mul_of_nonneg_left (stiff_bounds (H:=H) h₀ n v).1 (inv_nonneg.mpr hh.le)
  have h₂ (n) (v) : ‖h⁻¹ • stiff H n v‖ ≤ B * ‖v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    simpa only [B,div_eq_inv_mul,← mul_assoc] using
      mul_le_mul_of_nonneg_left (stiff_bounds (H:=H) h₀ n v).2 (inv_nonneg.mpr hh.le)
  refine ⟨max (B+k) (ρ*(A-k))⁻¹,lt_max_of_lt_left (by positivity),
    fun n x y => ?_,fun n x y => ?_,fun n y => ?_⟩
  · rw [decompose (H:=H) hB,decompose (H:=H) hB,← map_sub,add_sub_add_comm,← smul_sub,← map_sub]
    refine (H.limits n _).2.trans ((norm_add_le _ _).trans ?_)
    refine (add_le_add (h₂ n _) (hf n x y)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · rw [decompose (H:=H) hB,decompose (H:=H) hB,← map_sub,add_sub_add_comm,← smul_sub,← map_sub]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    rw [le_inv_mul_iff₀ (by positivity),mul_assoc]
    refine le_trans ?_ (H.limits n _).1
    apply mul_le_mul_of_nonneg_left _ hρ.le
    have hl := norm_sub_le (h⁻¹ • stiff H n (x-y) + (force S n x-force S n y))
      (force S n x-force S n y)
    rw [add_sub_cancel_right] at hl
    linarith only [hl,h₁ n (x-y),hf n x y]
  · have hg := perturb_onto (A:=A) (h⁻¹ • stiff H n) (force S n) (h₁ n) (hf n) hk hs
    obtain ⟨x,hx⟩ := hg (back H n y)
    refine ⟨x,?_⟩
    rw [decompose (H:=H) hB]
    exact (congrArg (S.R (n+1)) hx).trans (back_cancel _ _)

theorem free (hz : ∀ n x, S.after n x + S.before (n+1) x = 0) :
    ∃ C, Regular S C :=
  weak_force (H:=H) hh h₀ hB (k:=0) le_rfl
    (by have := H.positive; positivity) (by simp [force,hz])

assert_kernel_only weak_force
assert_kernel_only free
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
