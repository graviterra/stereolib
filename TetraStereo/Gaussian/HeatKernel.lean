import TetraStereo.Gaussian.HeatRate
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Filter Set Real Metric Module
open scoped Topology ENNReal Pointwise
noncomputable section
namespace GaussianNoise.Heat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D : ℝ → E → ℝ} {d Z : ℝ}

/-- The completed-square form. The normalizing constant Z is positive and
the hypotheses on integrals will fix its normalization. -/
def density (Z : ℝ) (D : ℝ → E → ℝ) (σ : ℝ) (x : E) :=
  Z / σ ^ finrank ℝ E * exp (-((‖x‖ / σ)^2 / 2)) * D σ⁻¹ ((σ^2)⁻¹ • x)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Continuity and exclusion of closer zeros imply uniform positivity
on the full expanding interior ball. -/
theorem interior (hz : 0 < Z) (hc : Continuous (Function.uncurry D))
    (h0 : D 0 0 = 1) (hzero : ∀ θ, ‖θ‖ < d → D 0 θ ≠ 0)
    {r : ℝ} (hr : r < d) :
    ∀ᶠ σ : ℝ in atTop, ∀ x, ‖x‖ ≤ r * σ^2 → 0 < density Z D σ x := by
  have hp (θ : E) (hθ : θ ∈ closedBall (0 : E) r) : 0 < D 0 θ := by
    have hb : ‖θ‖ ≤ r := by simpa using mem_closedBall.mp hθ
    by_contra! h
    have ht : Continuous (fun t : ℝ => D 0 (t • θ)) :=
      hc.comp (show Continuous (fun t : ℝ => ((0 : ℝ), t • θ)) by fun_prop)
    obtain ⟨t, ht', he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
      ht.continuousOn (show 0 ∈ Icc (D 0 ((1 : ℝ) • θ)) (D 0 ((0 : ℝ) • θ)) by simp [h, h0])
    apply hzero _ _ he
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht'.2).trans_lt (hb.trans_lt hr)
  haveI := FiniteDimensional.proper ℝ E
  have hpos : ∀ᶠ h : ℝ in 𝓝 0, ∀ θ ∈ closedBall (0 : E) r, 0 < D h θ :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      (P := fun h θ => 0 < D h θ) fun θ hθ =>
        hc.continuousAt.eventually (lt_mem_nhds (hp θ hθ))
  filter_upwards [tendsto_inv_atTop_zero.eventually hpos, eventually_gt_atTop (0:ℝ)]
    with σ hh hσ
  intro x hx
  have hθ : (σ^2)⁻¹ • x ∈ closedBall (0 : E) r := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        inv_mul_eq_div, div_le_iff₀ (by positivity)]
    exact hx
  exact mul_pos (by positivity) (hh _ hθ)

/-- Beyond an inner radius t > r, retain an integrable Gaussian envelope. -/
theorem tail_split {r t C : ℝ} (hr : 0 < r) (hrt : r < t) (hC : 0 < C) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ σ : ℝ in atTop, ∀ y : ℝ, t * σ^2 ≤ y →
      -((y / σ)^2 / 2) + C * (y / σ^2)^2 ≤ -(r^2/2)*σ^2 - a * (y/σ)^2 := by
  have ht := hr.trans hrt
  let a := (t^2 - r^2) / (4 * t^2)
  have ha : 0 < a := div_pos (by nlinarith) (by positivity)
  have he : (1 / 2 - 2 * a) * t^2 = r^2 / 2 := by unfold a; field_simp; ring
  have hb : 0 ≤ 1 / 2 - 2 * a := by
    exact nonneg_of_mul_nonneg_left (he.ge.trans' (by positivity)) (by positivity : 0 < t^2)
  refine ⟨a, ha, ?_⟩
  have hh : Tendsto (fun σ : ℝ => C / σ^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  filter_upwards [hh.eventually (gt_mem_nhds ha), eventually_gt_atTop (0:ℝ)] with σ h hσ
  intro y hy
  have h₁ : t * σ ≤ y / σ := (le_div_iff₀ hσ).mpr (by nlinarith)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2) hb
  rw [mul_pow, ← mul_assoc, he] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (le_of_lt h) (sq_nonneg (y / σ))
  have h₄ : C * (y / σ^2)^2 = C / σ^2 * (y / σ)^2 := by field_simp
  rw [h₄]
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- A real negative value supplies a nearest zero, with positive radius. -/
theorem nearest_zero {M : E → ℝ} (hc : Continuous M) (h0 : M 0 = 1)
    {w : E} (hw : M w < 0) :
    ∃ θ, 0 < ‖θ‖ ∧ M θ = 0 ∧ ∀ x, ‖x‖ < ‖θ‖ → M x ≠ 0 := by
  have ht : Continuous (fun t : ℝ => M (t • w)) := hc.comp (by fun_prop)
  obtain ⟨t, _, he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    ht.continuousOn (show 0 ∈ Icc (M ((1 : ℝ) • w)) (M ((0 : ℝ) • w)) by simp [hw.le,h0])
  haveI := FiniteDimensional.proper ℝ E
  let K := closedBall (0 : E) ‖t • w‖ ∩ {x | M x = 0}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_eq hc continuous_const)
  have htK : t • w ∈ K := ⟨by simp, he⟩
  obtain ⟨θ,hθ,hmin⟩ := hk.exists_isMinOn ⟨_,htK⟩ continuous_norm.continuousOn
  have hz : M θ = 0 := hθ.2
  refine ⟨θ, norm_pos_iff.mpr (by intro h; rw [h,h0] at hz; exact one_ne_zero hz), hz, ?_⟩
  intro x hx hy
  have hb : ‖x‖ ≤ ‖t • w‖ := hx.le.trans (hmin htK)
  exact hx.not_ge (hmin ⟨by simpa using hb,hy⟩)

/-- Gaussian integrability by bounding consecutive shells of a norm ball. -/
theorem radial_integrable (μ : Measure E) [μ.IsAddHaarMeasure] (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : E => exp (-a * ‖x‖^2)) μ := by
  haveI := FiniteDimensional.proper ℝ E
  let S (n : ℕ) := closedBall (0 : E) n ∩ {x | (n : ℝ) - 1 ≤ ‖x‖}
  have hcover : (⋃ n, S n) = univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨⌈‖x‖⌉₊, ?_, ?_⟩
    · simpa using Nat.le_ceil ‖x‖
    · change (⌈‖x‖⌉₊ : ℝ) - 1 ≤ ‖x‖
      linarith [Nat.ceil_lt_add_one (norm_nonneg x)]
  rw [← integrableOn_univ, ← hcover]
  apply integrableOn_iUnion_of_summable_integral_norm
  · intro n
    have hc : Continuous (fun x : E => exp (-a * ‖x‖^2)) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Set.inter_subset_left
  · have hsum := (Real.summable_pow_mul_exp_neg_nat_mul (finrank ℝ E) ha).mul_left
      (exp (2 * a) * μ.real (closedBall 0 1))
    refine hsum.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
    intro n
    have hs : S n ⊆ closedBall (0 : E) n := inter_subset_left
    have hfin : μ (closedBall (0 : E) n) < ∞ := isBounded_closedBall.measure_lt_top
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    apply le_trans (norm_setIntegral_le_of_norm_le_const
      (C := exp (2 * a + -a * n)) ((measure_mono hs).trans_lt hfin) ?_)
    · apply le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hs hfin.ne) (exp_pos _).le)
      rw [Measure.addHaar_real_closedBall' μ _ (by positivity), exp_add]
      exact le_of_eq (by ring)
    · intro x hx
      have hb : (n : ℝ) - 1 ≤ ‖x‖ := hx.2
      simp only [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
      have h : (n : ℝ) - 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
      nlinarith

#print axioms nearest_zero
#print axioms radial_integrable

theorem mass_upper (hz : 0 < Z) (hc : Continuous (Function.uncurry D))
    (h0 : D 0 0 = 1) (hzero : ∀ θ, ‖θ‖ < d → D 0 θ ≠ 0)
    (hf : ∀ᶠ σ in atTop, Integrable (density Z D σ) μ)
    (growth : ∃ C : ℝ, 0 < C ∧ ∀ᶠ σ : ℝ in atTop, ∀ θ,
      |D σ⁻¹ θ| ≤ C * exp (C * ‖θ‖^2)) (r : ℝ) (hr : 0 < r) (hrd : r < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ σ in atTop,
      negMass μ (density Z D σ) ≤ A * exp (-(r^2 / 2) * σ^2) := by
  obtain ⟨t, hrt, htd⟩ := exists_between hrd
  obtain ⟨C, hC, hb⟩ := growth
  obtain ⟨a, ha, hs⟩ := tail_split hr hrt hC
  let g := fun x : E => exp (-a * ‖x‖^2)
  have hi : Integrable g μ := radial_integrable μ a ha
  have hnn : 0 ≤ ∫ x, g x ∂μ := integral_nonneg fun _ => (exp_pos _).le
  refine ⟨1 + Z * C * ∫ x, g x ∂μ, by positivity, ?_⟩
  filter_upwards [hf, hb, hs, interior hz hc h0 hzero htd, eventually_gt_atTop (0 : ℝ)]
    with σ hi' hb' hs' hp hσ
  let K := Z / σ ^ finrank ℝ E * C * exp (-(r^2 / 2) * σ^2)
  have hK : 0 < K := by unfold K; positivity
  calc
    _ ≤ ∫ x, K * g (σ⁻¹ • x) ∂μ := by
      refine integral_mono hi'.neg.pos_part ((hi.comp_smul (inv_ne_zero hσ.ne')).const_mul K) ?_
      intro x
      have hp' : 0 < K * g (σ⁻¹ • x) := mul_pos hK (exp_pos _)
      refine max_le ?_ hp'.le
      rcases le_total ‖x‖ (t * σ^2) with hx | hx
      · exact (neg_nonpos.mpr (hp x hx).le).trans hp'.le
      apply (neg_le_abs (density Z D σ x)).trans
      unfold density
      rw [abs_mul, abs_of_pos (by positivity : 0 < Z / σ ^ finrank ℝ E * exp _)]
      apply (mul_le_mul_of_nonneg_left (hb' _) (by positivity)).trans
      dsimp only [K, g]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < (σ^2)⁻¹), abs_of_pos (by positivity : 0 < σ⁻¹),
          inv_mul_eq_div, inv_mul_eq_div]
      have h := exp_le_exp.mpr (hs' ‖x‖ hx)
      rw [exp_add, sub_eq_add_neg, exp_add, ← neg_mul a] at h
      convert mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Z / σ ^ finrank ℝ E * C)
        using 1 <;> ring
    _ ≤ _ := by
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg μ g hσ.le, smul_eq_mul]
      unfold K
      have he := exp_pos (-(r^2 / 2) * σ^2)
      field_simp
      nlinarith

variable {m : ℕ}

def orthants (e : E ≃L[ℝ] (Fin m → ℝ)) : Set (Set E) :=
  Set.range fun a : Fin m → ℝ => {x | ∀ i, a i ≤ e x i}

omit [FiniteDimensional ℝ E] in
theorem orthants_measurable (e : E ≃L[ℝ] (Fin m → ℝ)) :
    ∀ S ∈ orthants e, MeasurableSet S := by
  rintro _ ⟨a, rfl⟩
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
    ((continuous_apply i).comp e.continuous).measurable

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem half_open (e : E ≃L[ℝ] (Fin m → ℝ)) (a b : Fin m → ℝ) (h : ∀ i, a i ≤ b i) :
    Box (orthants e) m {x | ∀ i, a i ≤ e x i ∧ e x i < b i} := by
  have aux (s : Finset (Fin m)) (c : Fin m → ℝ) (hc : ∀ i, c i ≤ b i) :
      Box (orthants e) s.card {x | (∀ i, c i ≤ e x i) ∧ ∀ i ∈ s, e x i < b i} := by
    induction s using Finset.induction_on generalizing c with
    | empty =>
      simp only [Finset.card_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        and_true]
      exact .base ⟨c, rfl⟩
    | @insert i s hi ih =>
      let c' := Function.update c i (b i)
      have hc' : ∀ j, c' j ≤ b j := by
        intro j
        by_cases hj : j = i <;> simp [c', hj, hc]
      have he (x : E) : (∀ j, c' j ≤ e x j) ↔ (∀ j, c j ≤ e x j) ∧ b i ≤ e x i := by
        constructor
        · intro h'
          have hii : b i ≤ e x i := by simpa [c'] using h' i
          refine ⟨fun j => ?_, hii⟩
          by_cases hj : j = i
          · subst j; exact (hc i).trans hii
          · simpa [c', hj] using h' j
        · rintro ⟨h₁,h₂⟩ j
          by_cases hj : j = i <;> simp [c', hj, h₁, h₂]
      rw [Finset.card_insert_of_notMem hi]
      have hcut := Box.cut (ih c hc) (ih c' hc')
        (fun x hx => ⟨((he x).mp hx.1).1, hx.2⟩)
      convert hcut using 1
      ext x
      simp only [mem_setOf_eq, Set.mem_diff, he, Finset.forall_mem_insert, lt_iff_not_ge]
      tauto
  simpa [forall_and] using aux Finset.univ a h

#print axioms interior
#print axioms tail_split
#print axioms mass_upper
#print axioms orthants_measurable
#print axioms half_open

omit [BorelSpace E] in
/-- Every open neighborhood contains a positive-volume half-open box.
All its positive dilations and translates are differences of upper orthants. -/
theorem box_neighborhood (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] (Fin m → ℝ)) (u : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Set E, u ∈ Q ∧ Q ⊆ ball u δ ∧ 0 < μ.real Q ∧
      ∀ (p : E) (σ : ℝ), 0 < σ →
        Box (orthants e) m ((fun v => p + σ • v) '' Q) := by
  obtain ⟨ε,hε,h⟩ := Metric.continuousAt_iff.mp (e.symm.continuous.continuousAt (x := e u)) δ hδ
  let a := fun i => e u i - ε / 2
  let b := fun i => e u i + ε / 2
  let Q := {x | ∀ i, a i ≤ e x i ∧ e x i < b i}
  have hQ : Q ⊆ ball u δ := by
    intro x hx
    have hh : dist (e x) (e u) < ε := by
      rw [dist_eq_norm, pi_norm_lt_iff hε]
      intro i
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
      have hi := hx i
      dsimp [a,b] at hi
      constructor <;> linarith
    simpa using h hh
  have hu : Q ∈ 𝓝 u := by
    have hu' : ∀ᶠ x in 𝓝 u, dist (e x) (e u) < ε / 2 :=
      e.continuous.continuousAt.eventually (ball_mem_nhds _ (half_pos hε))
    filter_upwards [hu'] with x hx
    rw [dist_eq_norm, pi_norm_lt_iff (half_pos hε)] at hx
    intro i
    have hi := hx i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at hi
    dsimp [a,b]
    constructor <;> linarith
  haveI := FiniteDimensional.proper ℝ E
  refine ⟨Q, mem_of_mem_nhds hu, hQ, ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds hu).ne'
    ((isBounded_ball.subset hQ).measure_lt_top.ne), ?_⟩
  intro p σ hσ
  have hbox := half_open e (fun i => e p i + σ * a i) (fun i => e p i + σ * b i)
    (fun i => add_le_add_right (mul_le_mul_of_nonneg_left (by dsimp [a,b]; linarith) hσ.le) _)
  convert hbox using 1
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩ i
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left (hv i).1 hσ.le) _,
      add_lt_add_right (mul_lt_mul_of_pos_left (hv i).2 hσ) _⟩
  · intro hx
    refine ⟨σ⁻¹ • (x - p), ?_, by simp [smul_inv_smul₀ hσ.ne']⟩
    intro i
    simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      inv_mul_eq_div, le_div_iff₀ hσ, div_lt_iff₀ hσ]
    constructor <;> linarith [(hx i).1, (hx i).2]

theorem volume_shift (μ : Measure E) [μ.IsAddHaarMeasure] (Q : Set E) (p : E)
    {σ : ℝ} (hσ : 0 < σ) :
    μ.real ((fun v => p + σ • v) '' Q) = σ ^ finrank ℝ E * μ.real Q := by
  change μ.real (((fun x => p + x) ∘ (fun v => σ • v)) '' Q) = _
  rw [Set.image_comp, image_add_left, Measure.real, measure_preimage_add]
  change (μ (σ • Q)).toReal = _
  rw [Measure.addHaar_smul_of_nonneg μ hσ.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

#print axioms box_neighborhood
#print axioms volume_shift

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Evaluate the Gaussian and the tilt on the moving box, keeping the
linear loss in the exponent. -/
theorem moving_bound {θ v : E} {σ k a B : ℝ} {j : ℕ}
    (hz : 0 < Z) (hσ : 0 < σ) (hk : 0 < k) (ha : 0 < a)
    (hv : ‖v‖ ≤ B) (hD : σ^j * D σ⁻¹ (θ + σ⁻¹ • v) ≤ -a) :
    ‖σ^2 • θ + σ • v‖ ≤ ‖θ‖ * σ^2 + B * σ ∧
    σ ^ finrank ℝ E * k * density Z D σ (σ^2 • θ + σ • v) ≤
      -(k * Z * a * exp (-(B^2 / 2)) * scale ‖θ‖ (‖θ‖ * B) j σ) := by
  have hb := norm_add_le (σ^2 • θ) (σ • v)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (sq_pos_of_pos hσ), abs_of_pos hσ] at hb
  have hb' : ‖σ^2 • θ + σ • v‖ ≤ ‖θ‖ * σ^2 + B * σ := by nlinarith
  have hn : ‖σ^2 • θ + σ • v‖ / σ ≤ ‖θ‖ * σ + B := (div_le_iff₀ hσ).mpr (by nlinarith)
  have ht : exp (-(B^2 / 2)) * exp (-(‖θ‖^2 / 2)*σ^2 - ‖θ‖ * B * σ) ≤
      exp (-((‖σ^2 • θ + σ • v‖ / σ)^2 / 2)) := by
    rw [← exp_add, exp_le_exp]
    nlinarith [pow_le_pow_left₀ (by positivity) hn 2]
  have hu : (σ^2)⁻¹ • (σ^2 • θ + σ • v) = θ + σ⁻¹ • v := by
    rw [smul_add, inv_smul_smul₀ (by positivity : σ^2 ≠ 0), ← mul_smul,
        show (σ^2)⁻¹ * σ = σ⁻¹ by field_simp]
  refine ⟨hb', ?_⟩
  unfold density scale
  rw [hu]
  have h₁ := mul_le_mul_of_nonneg_left hD
    (by positivity : 0 ≤ k * Z * exp (-((‖σ^2 • θ + σ • v‖ / σ)^2 / 2)))
  have h₂ := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ k * Z * a)
  have h₃ : k * Z * exp (-((‖σ^2 • θ + σ • v‖ / σ)^2 / 2)) * (σ^j * D σ⁻¹ (θ + σ⁻¹ • v)) ≤
      -(k * Z * a * exp (-(B^2 / 2)) * exp (-(‖θ‖^2 / 2)*σ^2 - ‖θ‖ * B * σ)) := by linarith
  convert div_le_div_of_nonneg_right h₃ (by positivity : 0 ≤ σ^j) using 1 <;> field_simp

/-- Uniform little-o at the first nonzero order suffices. This follows, in
particular, from the stated order j+1 remainder on bounded sets. -/
def Leading (D : ℝ → E → ℝ) (θ : E) (j : ℕ) (H : E → ℝ) :=
  ∀ B ε : ℝ, 0 < ε → ∀ᶠ σ : ℝ in atTop, ∀ v : E, ‖v‖ ≤ B →
    |σ^j * D σ⁻¹ (θ + σ⁻¹ • v) - H v| ≤ ε

def firstNegative (f : E → ℝ) := sInf {r : ℝ | ∃ x, f x < 0 ∧ ‖x‖ = r}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Box.measurable' {X : Type*} [MeasurableSpace X] {t : Set (Set X)}
    {S : Set X} (hb : Box t m S) (h : ∀ A ∈ t, MeasurableSet A) : MeasurableSet S := by
  induction hb with
  | base h' => exact h _ h'
  | cut _ _ _ h₁ h₂ => exact h₁.diff h₂

/-- The box construction works even when the unperturbed zero has even order. -/
theorem moving_box (e : E ≃L[ℝ] (Fin m → ℝ)) {θ : E} {H : E → ℝ} {j : ℕ}
    (hz : 0 < Z) (hH : Continuous H) (hn : ∃ u, H u < 0) (hlead : Leading D θ j H)
    (hf : ∀ᶠ σ in atTop, Integrable (density Z D σ) μ)
    (hm : ∀ᶠ σ in atTop, ∫ x, density Z D σ x ∂μ = 1) :
    ∃ c B : ℝ, 0 < c ∧ ∀ᶠ σ in atTop,
      (c * scale ‖θ‖ (‖θ‖ * B) j σ / 2 ^ m ≤ error μ (density Z D σ) (orthants e) ∧
       error μ (density Z D σ) (orthants e) ≤ negMass μ (density Z D σ)) ∧
      (∃ x, density Z D σ x < 0 ∧ ‖x‖ ≤ ‖θ‖ * σ^2 + B * σ) := by
  obtain ⟨u, hu⟩ := hn
  let a := -H u / 4
  have ha : 0 < a := by dsimp [a]; linarith
  have hh : ∀ᶠ v in 𝓝 u, H v < -2 * a :=
    hH.continuousAt.eventually (gt_mem_nhds (by dsimp [a]; linarith : H u < -2 * a))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hh
  obtain ⟨Q, huQ, hQ, hv, hbox⟩ := box_neighborhood μ e u hδ
  let c := μ.real Q * Z * a * exp (-( (‖u‖ + δ)^2 / 2))
  have hc : 0 < c := by unfold c; positivity
  let B := ‖u‖ + δ
  refine ⟨c, B, hc, ?_⟩
  filter_upwards [hf, hm, hlead B a ha, eventually_gt_atTop (0:ℝ)] with σ hi hm' hD hσ
  let S := (fun v => σ^2 • θ + σ • v) '' Q
  have hS : Box (orthants e) m S := hbox _ _ hσ
  have hs : MeasurableSet S := hS.measurable' (orthants_measurable e)
  have he : μ.real S = σ ^ finrank ℝ E * μ.real Q := volume_shift μ Q _ hσ
  have hV : 0 < μ.real S := by rw [he]; positivity
  have hfin : μ S ≠ ∞ := by
    intro h
    rw [Measure.real, h, ENNReal.toReal_top] at hV
    exact lt_irrefl _ hV
  have hb (x : E) (hx : x ∈ S) : ‖x‖ ≤ ‖θ‖ * σ^2 + B * σ ∧
      μ.real S * density Z D σ x ≤ -(c * scale ‖θ‖ (‖θ‖ * B) j σ) := by
    obtain ⟨v, hv', rfl⟩ := hx
    have h₁ : H v < -2 * a := hδ' (hQ hv')
    have h₂ : ‖v‖ ≤ B := by
      have h := dist_triangle v u 0
      rw [dist_zero_right, dist_zero_right] at h
      dsimp [B]; linarith [mem_ball.mp (hQ hv')]
    rw [he]
    exact moving_bound hz hσ hv ha h₂ (by linarith [(abs_le.mp (hD v h₂)).2])
  refine ⟨box_error hi (orthants_measurable e) hm' hS hs hV hfin (fun x hx => (hb x hx).2), ?_⟩
  obtain ⟨hx, hy⟩ := hb _ ⟨u, huQ, rfl⟩
  refine ⟨_, ?_, hx⟩
  exact neg_of_mul_neg_right (hy.trans_lt (by unfold scale; exact neg_neg_of_pos (by positivity))) hV.le

#print axioms moving_bound
#print axioms Box.measurable'
#print axioms moving_box

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem location {f : ℝ → E → ℝ} {B : ℝ}
    (inside : ∀ r, r < d → ∀ᶠ σ : ℝ in atTop, ∀ x, ‖x‖ ≤ r * σ^2 → 0 < f σ x)
    (outside : ∀ᶠ σ in atTop, ∃ x, f σ x < 0 ∧ ‖x‖ ≤ d * σ^2 + B * σ) :
    Tendsto (fun σ => firstNegative (f σ) / σ^2) atTop (𝓝 d) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨r,hr,hrd⟩ := exists_between ha
    filter_upwards [inside r hrd, outside, eventually_gt_atTop (0:ℝ)] with σ hi ho hσ
    obtain ⟨x,hx,_⟩ := ho
    refine hr.trans_le ((le_div_iff₀ (by positivity : 0 < σ^2)).mpr ?_)
    refine le_csInf ⟨‖x‖,x,hx,rfl⟩ ?_
    rintro _ ⟨y,hy,rfl⟩
    exact le_of_not_ge fun h => (hi y h).not_gt hy
  · intro a ha
    have h : Tendsto (fun σ : ℝ => B / σ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [outside, h.eventually (gt_mem_nhds (sub_pos.mpr ha)),
      eventually_gt_atTop (0:ℝ)] with σ ho hb hσ
    obtain ⟨x,hx,hx'⟩ := ho
    have hi : firstNegative (f σ) ≤ ‖x‖ := by
      refine csInf_le ⟨0, ?_⟩ ⟨x,hx,rfl⟩
      rintro _ ⟨y,_,rfl⟩
      exact norm_nonneg _
    apply (div_lt_iff₀ (by positivity : 0 < σ^2)).mpr
    have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ hσ).mp hb) hσ
    linarith

/-- §§9–9.1, conditional on the distributional inputs. The coordinates are
specified by a continuous linear equivalence. For the intended application
E carries its Euclidean norm, μ is volume and γ is the standard Gaussian.
The mean-zero condition uses γ only through full support and integrability.
Neither upper/lower discrepancy estimates nor location estimates are inputs. -/
theorem gaussian_rate (e : E ≃L[ℝ] (Fin m → ℝ)) {θ : E} {H : E → ℝ} {j : ℕ}
    (γ : Measure E) [γ.IsOpenPosMeasure]
    (hz : 0 < Z) (hc : Continuous (Function.uncurry D))
    (h0 : D 0 0 = 1) (hθ : D 0 θ = 0) (hzero : ∀ w, ‖w‖ < ‖θ‖ → D 0 w ≠ 0)
    (hm : ∀ᶠ σ in atTop, ∫ x, density Z D σ x ∂μ = 1)
    (growth : ∃ C : ℝ, 0 < C ∧ ∀ᶠ σ : ℝ in atTop, ∀ w,
      |D σ⁻¹ w| ≤ C * exp (C * ‖w‖^2))
    (hH : Continuous H) (hi : Integrable H γ) (hn : H ≠ 0)
    (hmean : ∫ v, H v ∂γ = 0) (hlead : Leading D θ j H) :
    Tendsto (fun σ => log (negMass μ (density Z D σ)) / σ^2) atTop (𝓝 (-(‖θ‖^2 / 2))) ∧
    Tendsto (fun σ => log (error μ (density Z D σ) (orthants e)) / σ^2)
      atTop (𝓝 (-(‖θ‖^2 / 2))) ∧
    Tendsto (fun σ => firstNegative (density Z D σ) / σ^2) atTop (𝓝 ‖θ‖) := by
  have hd : 0 < ‖θ‖ := norm_pos_iff.mpr (by intro h; rw [h, h0] at hθ; exact one_ne_zero hθ)
  have hf : ∀ᶠ σ in atTop, Integrable (density Z D σ) μ := by
    filter_upwards [hm] with σ h
    by_contra hi
    rw [integral_undef hi] at h
    exact zero_ne_one h
  obtain ⟨c,B,hc',hl⟩ := moving_box e hz hH (negative_coefficient hH hi hn hmean) hlead hf hm
  have hupper := mass_upper hz hc h0 hzero hf growth
  have hlow : ∀ᶠ σ in atTop, c / 2^m * scale ‖θ‖ (‖θ‖ * B) j σ ≤
      error μ (density Z D σ) (orthants e) := by
    filter_upwards [hl] with σ h
    rw [div_mul_eq_mul_div]
    exact h.1.1
  have hmid := hl.mono (fun _ h => h.1.2)
  have hc'' : 0 < c / 2^m := by positivity
  refine ⟨rate hd hc'' ((hlow.and hmid).mono fun _ h => h.1.trans h.2) hupper, rate hd hc'' hlow ?_,
    location (fun _ hr => interior hz hc h0 hzero hr) (hl.mono fun _ h => h.2)⟩
  intro r hr hr'
  obtain ⟨A,hA,hU⟩ := hupper r hr hr'
  exact ⟨A,hA, (hmid.and hU).mono fun _ h => h.1.trans h.2⟩

#print axioms location
#print axioms gaussian_rate
end GaussianNoise.Heat
