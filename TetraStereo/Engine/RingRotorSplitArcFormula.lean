import TetraStereo.Engine.RingRotorSplitArcAdd

/-! # Endpoint disagreement probability, including singular pairs -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Spectral.Arc
open Real MeasureTheory ProbabilityTheory Set Filter Launch

theorem risk_mul {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hp : n*x ≤ π) :
    risk (n*x) = n*risk x := by
  induction n with
  | zero => simp [risk_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hp ⊢
    rw [risk_add (by positivity) hx hp, ih (by linarith), add_mul, one_mul]

theorem risk_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ π) : risk x ≤ risk y := by
  have hp := risk_add hx (sub_nonneg.mpr h) (by linarith)
  rw [add_sub_cancel] at hp
  rw [hp]
  exact le_add_of_nonneg_right measureReal_nonneg

private theorem lower {x : ℝ} (hx : 0 ≤ x) (hp : x ≤ π) : x/π ≤ risk x := by
  have hπ := pi_pos
  by_contra! he
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x/π-risk x))
  have hd := sub_pos.mpr he
  have hn' : 0 < (n : ℝ) := (by positivity : 0 < 1 / (x/π-risk x)).trans hn
  let m := ⌊(n : ℝ)*(x/π)⌋₊
  have hu : (m : ℝ) ≤ n*(x/π) := Nat.floor_le (by positivity)
  have hl : n*(x/π) < (m : ℝ)+1 := Nat.lt_floor_add_one _
  have hq : (m : ℝ)*(π/n) ≤ x := by
    rw [← mul_div_assoc, div_le_iff₀ hn']
    rw [← mul_div_assoc, le_div_iff₀ hπ] at hu
    simpa [mul_comm] using hu
  have hv : (n : ℝ)*(π/n) = π := by field_simp
  have h := risk_mono (by positivity) hq hp
  rw [risk_mul (by positivity) m (hq.trans hp)] at h
  have hi := risk_mul (show 0 ≤ π/n by positivity) n hv.le
  rw [hv, risk_pi] at hi
  have hb := mul_le_mul_of_nonneg_left h hn'.le
  rw [mul_left_comm, ← hi, mul_one] at hb
  have hc := (div_lt_iff₀ hd).mp hn
  linarith

theorem angle_formula {x : ℝ} (hx : 0 ≤ x) (hp : x ≤ π) : risk x = x/π := by
  have hπ := pi_pos
  have h := risk_add hx (sub_nonneg.mpr hp) (by linarith)
  rw [add_sub_cancel, risk_pi] at h
  have h' := lower (sub_nonneg.mpr hp) (by linarith)
  rw [sub_div, div_self hπ.ne'] at h'
  exact le_antisymm (by linarith) (lower hx hp)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ} {r : ℝ}

theorem PairLaw.disagreement (h : PairLaw μ X Y r) (hx : Measurable X) (hy : Measurable Y)
    (hl : -1 ≤ r) (hu : r ≤ 1) :
    μ.real {w | X w * Y w < 0} = arccos r / π := by
  have hp : PairLaw μ X Y (cos (arccos r)) := by rwa [cos_arccos hl hu]
  exact (hp.event hx hy).trans (angle_formula (arccos_nonneg r) (arccos_le_pi r))

assert_kernel_only angle_formula
assert_kernel_only PairLaw.disagreement
end TetraStereo.Engine.RingSaddle.Spectral.Arc
