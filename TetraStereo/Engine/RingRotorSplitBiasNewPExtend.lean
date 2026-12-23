import TetraStereo.Engine.RingRotorSplitBiasNewPBound

/-! # Extension from the rationals by a local Cauchy estimate -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Vary.RegularPath

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem modulus {ω : Ω} (h : ω ∈ good X) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ p q : ℚ, |(p:ℝ)| < n → |(q:ℝ)| < n →
      dist (X p ω) (X q ω) ^ 2 ≤ B * dist (p:ℝ) q := by
  classical
  let D := ⨆ F, panel X n F ω
  refine ⟨D.toReal+1,by positivity,?_⟩
  intro p q hp hq
  let s : Points n := ⟨q,hq⟩
  let t : Points n := ⟨p,hp⟩
  have hf : quotient X q p ω ≤ D :=
    le_iSup_of_le ({s,t} : Finset (Points n)) <| le_iSup_of_le s <| le_iSup_of_le
      (by simp : s ∈ ({s,t} : Finset (Points n))) <| le_iSup_of_le t <| le_iSup_of_le
      (by simp : t ∈ ({s,t} : Finset (Points n))) le_rfl
  by_cases he : p = q
  · simp [he]
  have hd : 0 < |(p:ℝ) - q| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast he))
  have hu := ENNReal.toReal_mono (h n).ne hf
  rw [quotient, ENNReal.toReal_ofReal (by positivity), div_le_iff₀ hd] at hu
  rw [Real.dist_eq,Real.dist_eq,sq_abs]
  exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)

def ratEmbed : IsDenseInducing ((↑) : ℚ → ℝ) := Rat.isDenseEmbedding_coe_real.isDenseInducing

omit [MeasurableSpace Ω] in
theorem extend_limit {ω : Ω} (h : ω ∈ good X) (x : ℝ) :
    ∃ y : ℝ, Tendsto (fun q : ℚ => X q ω) (comap ((↑) : ℚ → ℝ) (𝓝 x)) (𝓝 y) := by
  haveI := ratEmbed.comap_nhds_neBot
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (|x|+1)
  obtain ⟨B,hB,hm⟩ := modulus h n
  let δ := min 1 (ε^2/(2*B))
  have hδ : 0 < δ := by unfold δ; positivity
  let U := {q : ℚ | dist (q:ℝ) x < δ}
  have hu : U ∈ comap ((↑) : ℚ → ℝ) (𝓝 x) :=
    preimage_mem_comap (Metric.ball_mem_nhds x hδ)
  have ha (q : ℚ) (hq : q ∈ U) : |(q:ℝ)| < n := by
    have hq' : dist (q:ℝ) x < 1 := lt_of_lt_of_le hq (min_le_left ..)
    rw [Real.dist_eq] at hq'
    linarith [abs_sub_abs_le_abs_sub (q:ℝ) x]
  refine ⟨(fun q : ℚ => X q ω) '' U, image_mem_map hu, ?_⟩
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  have hd : dist (p:ℝ) q < δ+δ :=
    (dist_triangle_right _ _ x).trans_lt (add_lt_add hp hq)
  have hl : δ * (2*B) ≤ ε^2 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  exact (hm p q (ha p hp) (ha q hq)).trans_lt
    ((mul_lt_mul_of_pos_left hd hB).trans_le (by linarith))

assert_kernel_only extend_limit
end TetraStereo.Engine.RingSaddle.Vary.RegularPath
