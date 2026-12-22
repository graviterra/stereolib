import TetraStereo.Engine.RingRotorSplitDepthNewNet

/-! # Sharp lower limit for reliable online costs, even after truncation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

variable [IsProbabilityMeasure μ] {W : ℝ → Ω → ℕ} {E : ℝ → Set Ω}

theorem overhead (r : ℝ) : Tendsto (fun L : ℝ => (r*L)^2 / checkpoints L) atTop (𝓝 0) := by
  have hh : Tendsto (fun L : ℝ => r^2/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ hh
  filter_upwards [eventually_gt_atTop 0] with L hL
  have he : L^3 ≤ (checkpoints L : ℝ) := Nat.le_ceil _
  have hn := (show 0 < L^3 by positivity).trans_le he
  rw [div_le_div_iff₀ hn hL]
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg r)]

def units (μ : Measure Ω) (v : ℝ) (W : ℝ → Ω → ℕ) (L : ℝ) :=
  v * (∫ ω, outlay (W L) (checkpoints L) ω ∂μ) / L^2

theorem Online.normalized (H : Online μ ℱ X K v) (hw : ∀ L, Rule ℱ (W L))
    (hr : 0 < r) (hL : 0 < L) :
    v * r^2 * (1 - μ.real (early X (r*L) (W L) (checkpoints L))) /
      (2*v + (r*L)^2 / checkpoints L) ≤ units μ v W L := by
  have hv := H.nondegenerate
  have hn : 0 < checkpoints L := Nat.ceil_pos.mpr (by positivity)
  let A := early X (r*L) (W L) (checkpoints L)
  have hs := H.bill (hw L) (mul_pos hr hL) hn (measurableSet_toMeasurable μ A)
    (subset_toMeasurable μ A)
  have eq : μ.real (toMeasurable μ A) = μ.real A := by simp [measureReal_def]
  rw [eq] at hs
  unfold units
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold A at hs
  nlinarith only [mul_le_mul_of_nonneg_left hs hv.le]

theorem Online.reliable (H : Online μ ℱ X K v) (hw : ∀ L, Rule ℱ (W L))
    (hc : Caught μ X W E) (he : Tendsto (fun L => μ.real (E L)) atTop (𝓝 0))
    {b : ℝ} (hb : b < 1/2) : ∀ᶠ L in atTop, b < units μ v W L := by
  obtain ⟨r,hr,hr'⟩ := exists_between (show max 0 (b+1/2) < 1 by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨hp,hb'⟩ := max_lt_iff.mp hr
  have hbr : b < r^2/2 := by nlinarith only [hb',sq_nonneg (1-r)]
  have hv := H.nondegenerate
  have hd := ((H.early_zero hw hc he hp hr').const_sub 1).const_mul (v*r^2)
  have hl := hd.div ((overhead r).const_add (2*v)) (by positivity : 2*v+0 ≠ 0)
  rw [show v*r^2*(1-0)/(2*v+0) = r^2/2 by field_simp; ring] at hl
  filter_upwards [hl.eventually (Ioi_mem_nhds hbr),eventually_gt_atTop 0] with L h hL
  exact lt_of_lt_of_le h (H.normalized hw hp hL)

assert_kernel_only Online.reliable
end TetraStereo.Engine.RingSaddle.Depth
