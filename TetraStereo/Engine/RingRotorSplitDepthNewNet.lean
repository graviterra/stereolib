import TetraStereo.Engine.RingRotorSplitDepthNewBoxBound

/-! # A finite net of deterministic barriers controls a random range -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}


def checkpoints (L : ℝ) := ⌈L^3⌉₊

def Caught (μ : Measure Ω) (X : ℕ → Ω → ℝ) (V : ℝ → Ω → ℕ) (E : ℝ → Set Ω) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ L in atTop, ∀ h ∈ Icc 0 L, ∀ᵐ ω ∂μ,
    ω ∈ box X (V L) L h (δ*L) (checkpoints L) →
      h ≤ stopped X L h (checkpoints L) ω → ω ∈ E L

omit [MeasurableSpace Ω] in
theorem cover (_hr : 0 < r) (hr' : r < 1) :
    ∃ t : Finset ℝ, (∀ x ∈ t, x ∈ Icc (0:ℝ) 1) ∧
    ∀ L : ℝ, 0 < L → ∀ (X : ℕ → Ω → ℝ) (V : Ω → ℕ) n,
      early X (r*L) V n ⊆ ⋃ x ∈ t, box X V L (x*L) ((1-r)/4*L) n := by
  have hd : 0 < (1-r)/4 := by linarith
  obtain ⟨t,ht,hf,hc⟩ := finite_cover_balls_of_compact
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) hd
  refine ⟨hf.toFinset,fun x hx => ht (hf.mem_toFinset.mp hx),?_⟩
  intro L hL Y W n ω hw
  obtain ⟨hn,hb⟩ := hw
  unfold span at hb
  have hz := inside (X := Y) ω (Nat.zero_le (W ω))
  rw [pos_zero] at hz
  have hy : (high Y (W ω) ω + 2*((1-r)/4)*L)/L ∈ Icc (0:ℝ) 1 := by
    have he := hz.2
    constructor
    · positivity
    · rw [div_le_iff₀ hL]
      nlinarith only [hb,hz.1,mul_lt_mul_of_pos_right hr' hL]
  obtain ⟨x,hx,hb'⟩ := mem_iUnion₂.mp (hc hy)
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hb'
  have hlo := (lt_div_iff₀ hL).mp (lt_sub_iff_add_lt.mp hb'.1)
  have hhi := (div_lt_iff₀ hL).mp (sub_lt_iff_lt_add.mp hb'.2)
  exact mem_iUnion₂.mpr ⟨x,hf.mem_toFinset.mpr hx,hn,by linarith,by linarith⟩

variable [IsProbabilityMeasure μ] {W : ℝ → Ω → ℕ} {E : ℝ → Set Ω}

theorem Online.box_zero (H : Online μ ℱ X K v) (hw : ∀ L, Rule ℱ (W L))
    (hc : Caught μ X W E) (he : Tendsto (fun L => μ.real (E L)) atTop (𝓝 0))
    (hd : 0 < δ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun L => μ.real (box X (W L) L (x*L) (δ*L) (checkpoints L))) atTop (𝓝 0) := by
  have ht : Tendsto (fun L => (2*μ.real (E L) + ((1+K)^2/v)/L)/δ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun L : ℝ => ((1+K)^2/v)/L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((he.const_mul 2).add h0).div_const δ
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ ht
  filter_upwards [hc δ hd,eventually_ge_atTop 1,eventually_ge_atTop K] with L h hL hk
  have hp := zero_lt_one.trans_le hL
  have hn : 0 < checkpoints L := Nat.ceil_pos.mpr (by positivity)
  have hh : x*L ∈ Icc (0:ℝ) L := ⟨mul_nonneg hx.1 hp.le,mul_le_of_le_one_left hp.le hx.2⟩
  have hu := H.box_bound (hw L) hp hh hn (E L) (h _ hh)
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ hp
  have hy : 0 ≤ μ.real (E L) := measureReal_nonneg
  unfold checkpoints at *
  nlinarith only [hu,mul_le_mul_of_nonneg_right hk hy,
    mul_le_mul_of_nonneg_left (residual_cubic H.nonneg H.nondegenerate hL) hp.le]

theorem Online.early_zero (H : Online μ ℱ X K v) (hw : ∀ L, Rule ℱ (W L))
    (hc : Caught μ X W E) (he : Tendsto (fun L => μ.real (E L)) atTop (𝓝 0))
    (hr : 0 < r) (hr' : r < 1) :
    Tendsto (fun L => μ.real (early X (r*L) (W L) (checkpoints L))) atTop (𝓝 0) := by
  obtain ⟨t,ht,hc'⟩ := cover (Ω := Ω) hr hr'
  let A := fun (L x : ℝ) => box X (W L) L (x*L) ((1-r)/4*L) (checkpoints L)
  have hz : Tendsto (fun L => ∑ x ∈ t, μ.real (A L x)) atTop (𝓝 (∑ _ ∈ t, (0:ℝ))) :=
    tendsto_finset_sum _ fun x hx => H.box_zero hw hc he (by linarith) (ht x hx)
  simp only [Finset.sum_const_zero] at hz
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ hz
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact (measureReal_mono (hc' L hL X (W L) _) (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le t (A L))

assert_kernel_only Online.early_zero
end TetraStereo.Engine.RingSaddle.Depth
