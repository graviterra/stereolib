import TetraStereo.Engine.RingRotorSplitRetroFiltration

/-! # A Brownian range hitting time has no deterministic atoms -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

open Wiener
variable {B : ℝ → Ω → ℝ} {ℋ : Filtration ℝ m} [IsProbabilityMeasure μ] {s t : ℝ}

/-- A strictly future Gaussian increment cannot be predicted exactly. -/
theorem no_predict (P : Process μ ℋ B) (hs : 0 ≤ s) (ht : s < t)
    {Y : Ω → ℝ} (hm : Measurable[ℋ s] Y) : ∀ᵐ ω ∂μ, B t ω ≠ Y ω := by
  let F := fun ω => Y ω - B s ω
  let G := fun ω => B t ω - B s ω
  have hf : Measurable[ℋ s] F := hm.sub (P.adapted _ hs)
  have hf' := hf.mono (ℋ.le _) le_rfl
  have hg : Measurable G := (P.meas (hs.trans ht.le)).sub (P.meas hs)
  have hi := P.independent s t hs ht.le F hf
  have he := (indepFun_iff_map_prod_eq_prod_map_map hf'.aemeasurable hg.aemeasurable).mp hi
  have hd : MeasurableSet {p : ℝ × ℝ | p.2 ≠ p.1} :=
    (measurableSet_eq_fun measurable_snd measurable_fst).compl
  have hx : ∀ᵐ p ∂μ.map (fun ω => (F ω,G ω)), p.2 ≠ p.1 := by
    rw [he,P.increments s t hs ht.le]
    apply (Measure.ae_prod_iff_ae_ae hd).mpr
    haveI := noAtoms_gaussianReal (μ := 0) (Real.toNNReal_pos.mpr (sub_pos.mpr ht)).ne'
    exact Eventually.of_forall fun x => Measure.ae_ne _ x
  filter_upwards [(ae_map_iff (hf'.prodMk hg).aemeasurable hd).mp hx] with ω hω
  exact fun h => hω (show G ω = F ω by simp [G,F,h])

theorem past_maxima (P : Process μ ℋ B) (hs : 0 ≤ s) (ht : s < t) :
    ∀ᵐ ω ∂μ, B t ω ≠ Wiener.peak B s ω - 1 ∧ B t ω ≠ 1 - Wiener.peak (-B) s ω := by
  have ha (u : ℝ) (hu : u ∈ Icc 0 s) : Measurable[ℋ s] (B u) :=
    (P.adapted _ hu.1).mono (ℋ.mono hu.2) le_rfl
  have hp : Measurable[ℋ s] (Wiener.peak B s) := peak_measurable (m := ℋ s) hs ha P.continuous
  have hn : Measurable[ℋ s] (Wiener.peak (-B) s) :=
    peak_measurable (m := ℋ s) (B := -B) hs (fun u hu => (ha u hu).neg) (fun ω => (P.continuous ω).neg)
  exact (no_predict P hs ht (hp.sub measurable_const)).and
    (no_predict P hs ht (measurable_const.sub hn))

omit [MeasurableSpace Ω] in
theorem past_high {ω : Ω} (hf : Extrema.Path (track B ω)) (hh : t = Extrema.hit (track B ω) 1)
    (he : B t ω = Extrema.low (track B ω) 1) :
    ∃ s : ℚ, 0 ≤ (s:ℝ) ∧ (s:ℝ) < t ∧ B t ω = Wiener.peak B s ω - 1 := by
  obtain ⟨u,hu,hv⟩ := hf.high_attained 1
  have hr := hf.range_eq zero_le_one
  have hut : u < t := by
    refine lt_of_le_of_ne (hu.2.trans hh.ge) fun e => ?_
    rw [e] at hv
    change B t ω = _ at hv
    linarith only [hr,he,hv]
  obtain ⟨s,hs,ht⟩ := exists_rat_btwn hut
  refine ⟨s,hu.1.trans hs.le,ht,?_⟩
  have hp : Wiener.peak B s ω = Extrema.high (track B ω) 1 := by
    unfold Wiener.peak
    exact IsGreatest.csSup_eq ⟨⟨u,⟨hu.1,hs.le⟩,hv⟩,by
      rintro _ ⟨v,hv,rfl⟩
      exact hf.le_high ⟨hv.1,hv.2.trans (ht.le.trans hh.le)⟩⟩
  linarith only [he,hp,hr]

theorem hit_diffuse (P : Process μ ℋ B) (t : ℝ) : ∀ᵐ ω ∂μ, time B 1 ω ≠ t := by
  have hp := ae_all_iff.mpr fun s : {s : ℚ // 0 ≤ (s:ℝ) ∧ (s:ℝ) < t} =>
    past_maxima P s.2.1 s.2.2
  filter_upwards [P.path,hp] with ω hf ho
  intro e
  have hh : t = Extrema.hit (track B ω) 1 := e.symm
  have hu := hf.extreme zero_le_one
  rw [←hh] at hu
  rcases hu with he|he
  · have hh' : t = Extrema.hit (track (-B) ω) 1 := hh.trans (Extrema.hit_neg _ _).symm
    have he' : (-B) t ω = Extrema.low (track (-B) ω) 1 := by
      change -(track B ω t) = Extrema.low (-(track B ω)) 1
      rw [Extrema.low,neg_neg,he]
    obtain ⟨s,hs,ht,hs'⟩ := past_high (B := -B) hf.neg hh' he'
    have h := (ho ⟨s,hs,ht⟩).2
    change -(B t ω) = _ at hs'
    exact h (by linarith only [hs'])
  · obtain ⟨s,hs,ht,hs'⟩ := past_high hf hh he
    exact (ho ⟨s,hs,ht⟩).1 hs'

assert_kernel_only hit_diffuse

end TetraStereo.Engine.RingSaddle.Depth
