import TetraStereo.Engine.RingRotorSplitDonskerFourth

/-! # Excursion probability on one arbitrary block of a bounded independent clock -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

def excursion (X : ℕ → Ω → ℝ) (h : ℝ) (n : ℕ) :=
  {ω | ∃ k ≤ n, h < |walk X k ω|}

omit [MeasurableSpace Ω] in
theorem stops (hh0 : 0 ≤ h) {ω : Ω} {n : ℕ} (hω : ω ∈ excursion X h n) :
    h^4 ≤ stopped X (2*h) h n ω ^ 4 := by
  obtain ⟨k,hk,hv⟩ := hω
  have he : SplitExit.walk (fun i => X i ω) k = walk X k ω := by
    clear hv hk
    induction k with
    | zero => rfl
    | succ k ih => rw [SplitExit.walk_step,ih,walk,walk,Finset.sum_range_succ]
  have hh : stopped X (2*h) h n ω ∉ Ico (h-2*h) h := by
    intro h'
    have h'' := (still_live (2*h) h (fun i => X i ω) n).mp h' k hk
    rw [he] at h''
    exact hv.not_ge (abs_le.mpr ⟨by linarith [h''.1],h''.2.le⟩)
  rw [mem_Ico,not_and_or,not_le,not_lt] at hh
  have hd : h ≤ |stopped X (2*h) h n ω| := by
    rw [le_abs]
    rcases hh with h'|h'
    · right; linarith
    · exact Or.inl h'
  refine (pow_le_pow_left₀ hh0 hd 4).trans_eq ?_
  rw [← abs_pow,abs_of_nonneg (by positivity)]

theorem excursion_bound (H : Clock μ X K v) (hh : 0 < h) (n : ℕ) :
    μ.real (excursion X h n) ≤ 4*n^2*K^4/h^4 := by
  have hz : h ∈ Icc (0:ℝ) (2*h) := ⟨hh.le,by linarith⟩
  have hi := stop_power H hz n 4
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono (fun _ hw => stops hh.le hw))
    (by positivity : 0 ≤ h^4)).trans
    ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ => by dsimp; positivity) hi (h^4)).trans (stopped_fourth H hz n))

assert_kernel_only excursion_bound
end TetraStereo.Engine.RingSaddle.Width
