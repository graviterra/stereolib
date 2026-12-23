import TetraStereo.Engine.RingRotorSplitBiasNewQModulus

/-! # The rational path admits a limit at every real time -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
namespace Dyadic
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℚ → Ω → ℝ}
    {C : ℝ} {s t : ℚ} {n m : ℕ}

variable {w : Ω}

omit [MeasurableSpace Ω] in
theorem modulus (hw : w ∈ regular X) (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q : ℚ, |(p:ℝ)| < m → |(q:ℝ)| < m →
      dist (p:ℝ) q < δ → dist (X p w) (X q w) < ε := by
  have h₀ : Tendsto (fun n : ℕ => damping^(n+1)/(1-damping)) atTop (𝓝 0) := by
    simpa only [zero_div,Function.comp_def] using
      (damp_limit.comp (tendsto_add_atTop_nat 1)).div_const (1-damping)
  have ht := (h₀.add damp_limit).add h₀
  rw [add_zero,add_zero] at ht
  obtain ⟨n,hn,hn'⟩ := ((eventually_forall_ge_atTop.mpr (hw.2 m)).and
    (ht.eventually (gt_mem_nhds he))).exists
  refine ⟨1/2^n,by positivity,fun p q hp hq hd => ?_⟩
  have h₁ := trace hw hn p hp
  have h₂ := trace hw hn q hq
  have h₃ := neighbors (hn n le_rfl) hp hq hd
  exact (dist_triangle _ (X (snap n q) w) _).trans_lt
    ((add_le_add ((dist_triangle _ (X (snap n p) w) _).trans
      (add_le_add (by rwa [dist_comm]) h₃)) h₂).trans_lt hn')

def embed : IsDenseInducing ((↑) : ℚ → ℝ) := Rat.isDenseEmbedding_coe_real.isDenseInducing

omit [MeasurableSpace Ω] in
theorem limit (hw : w ∈ regular X) (x : ℝ) :
    ∃ y : ℝ, Tendsto (fun q : ℚ => X q w) (comap ((↑) : ℚ → ℝ) (𝓝 x)) (𝓝 y) := by
  haveI := embed.comap_nhds_neBot
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (|x|+1)
  obtain ⟨δ,hδ,hh⟩ := modulus hw m hε
  let r := min 1 (δ/2)
  have hr : 0 < r := by unfold r; positivity
  let U := {q : ℚ | dist (q:ℝ) x < r}
  have hu : U ∈ comap ((↑) : ℚ → ℝ) (𝓝 x) :=
    preimage_mem_comap (Metric.ball_mem_nhds x hr)
  have ha (q : ℚ) (hq : q ∈ U) : |(q:ℝ)| < m := by
    have hq' : dist (q:ℝ) x < 1 := lt_of_lt_of_le hq (min_le_left ..)
    rw [Real.dist_eq] at hq'
    linarith [abs_sub_abs_le_abs_sub (q:ℝ) x]
  refine ⟨(fun q : ℚ => X q w) '' U, image_mem_map hu, ?_⟩
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  refine hh p q (ha _ hp) (ha _ hq) ?_
  exact (dist_triangle_right _ _ x).trans_lt ((add_lt_add hp hq).trans_le
    (show r+r ≤ δ by linarith [show r ≤ δ/2 from min_le_right _ _]))

assert_kernel_only modulus
assert_kernel_only limit
end Dyadic
end TetraStereo.Engine.RingSaddle.Wiener
