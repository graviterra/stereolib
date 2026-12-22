import TetraStereo.Gaussian.Sharp

/-! A single half-line of the sum score detects the signed law. The
layer integral proof uses Fubini only on actual probability spaces. -/
open MeasureTheory Real Set Filter
noncomputable section
namespace GaussianNoise.TailEvent
open GaussianNoise.Sharp
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def levels (P : Measure Ω) (f : Ω → ℝ) (r : ℝ) :=
  P.real {w | 0 < r ∧ r ≤ f w}

lemma layer {f : Ω → ℝ} (hf : Measurable f) (hi : Integrable f P) (hn : ∀ w, 0 ≤ f w) :
    Integrable (levels P f) ∧ (∫ r, levels P f r) = ∫ w, f w ∂P := by
  let S : Set (Ω × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ f p.1}
  have hs : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hf.comp measurable_fst))
  let g := S.indicator (fun _ => (1:ℝ))
  have row (w : Ω) : (fun r => g (w,r)) = (Ioc 0 (f w)).indicator (fun _ => (1:ℝ)) := rfl
  have area (w : Ω) : (∫ r, g (w,r)) = f w := by
    rw [row, integral_indicator measurableSet_Ioc, setIntegral_const,
      volume_real_Ioc_of_le (hn w), sub_zero, smul_eq_mul, mul_one]
  have col (r : ℝ) : (∫ w, g (w,r) ∂P) = levels P f r := by
    have hm : MeasurableSet {w | 0 < r ∧ r ≤ f w} :=
      hs.preimage (measurable_id.prodMk measurable_const)
    exact integral_indicator_one hm
  have ig : Integrable g (P.prod volume) := by
    refine (integrable_prod_iff (measurable_const.indicator hs).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · refine ae_of_all _ fun w => ?_
      change Integrable (fun r => g (w,r))
      rw [row, integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · have e (w : Ω) (r : ℝ) : ‖g (w,r)‖ = g (w,r) := by
        simp only [g, indicator]; split <;> simp
      change Integrable (fun w => ∫ r, ‖g (w,r)‖) P
      simp_rw [e, area]; exact hi
  have h := ig.integral_prod_right
  have h' := (integral_prod_symm g ig).symm.trans (integral_prod g ig)
  simp_rw [col] at h
  simp_rw [col,area] at h'
  exact ⟨h,h'⟩

lemma find_level {f g : Ω → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hi : Integrable f P) (hj : Integrable g P) (hp : ∀ w, 0 ≤ f w) (hq : ∀ w, 0 ≤ g w)
    {L : ℝ} (hl : 0 ≤ L) (big : L + 3 * (∫ w, g w ∂P) < ∫ w, f w ∂P) :
    ∃ r > L, 3 * P.real {w | r ≤ g w} < P.real {w | r ≤ f w} := by
  obtain ⟨hf,ef⟩ := layer mf hi hp
  obtain ⟨hg,eg⟩ := layer mg hj hq
  let b := (Ioc 0 L).indicator (fun _ => (1:ℝ))
  have hb : Integrable b := (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have eb : (∫ r, b r) = L := by
    unfold b
    rw [integral_indicator measurableSet_Ioc, setIntegral_const,
      volume_real_Ioc_of_le hl, sub_zero, smul_eq_mul, mul_one]
  by_contra! h
  have e : levels P f ≤ fun r => b r + 3 * levels P g r := by
    intro r
    change levels P f r ≤ b r + 3 * levels P g r
    by_cases hr : 0 < r
    · by_cases hL : r ≤ L
      · rw [show b r = 1 from indicator_of_mem (show r ∈ Ioc 0 L from ⟨hr,hL⟩) _]
        exact le_trans measureReal_le_one (le_add_of_nonneg_right (mul_nonneg (by norm_num)
          measureReal_nonneg))
      · simpa [levels, b, hr, hL] using h r (lt_of_not_ge hL)
    · simp [levels, b, hr]
  have z := integral_mono hf (show Integrable (fun r => b r + 3 * levels P g r)
    from hb.add (hg.const_mul 3)) e
  rw [ef, integral_add hb (hg.const_mul 3), eb, integral_const_mul, eg] at z
  exact big.not_ge z


variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def violates (μ ν : Measure ℝ) (b : ℝ) :=
  3 * (μ.prod ν).real {p | b ≤ p.1 + p.2} < (μ.prod ν).real {p | b ≤ 3*p.1 + p.2}

lemma exponential (t k : ℝ)
    (hi : Integrable (fun u => exp ((k*t)*u)) μ)
    (hj : Integrable (fun z => exp (t*z)) ν) :
    Integrable (fun p : ℝ × ℝ => exp (t*(k*p.1+p.2))) (μ.prod ν) ∧
    (∫ p, exp (t*(k*p.1+p.2)) ∂μ.prod ν) = moment μ (k*t) * moment ν t := by
  have e (p : ℝ × ℝ) : exp (t*(k*p.1+p.2)) = exp ((k*t)*p.1) * exp (t*p.2) := by
    rw [← exp_add]; congr 1; ring
  simp_rw [e]
  exact ⟨hi.mul_prod hj, integral_prod_mul (fun u : ℝ => exp ((k*t)*u)) (fun z : ℝ => exp (t*z))⟩

lemma tail_test {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (hi : ∀ s, Integrable (fun u => exp (s*u)) μ)
    (hj : Integrable (fun z => exp (t*z)) ν)
    (big : L + 3 * (moment μ t * moment ν t) < moment μ (3*t) * moment ν t) :
    ∃ b, L < exp (t*b) ∧ violates μ ν b := by
  obtain ⟨hf,ef⟩ := exponential t 3 (hi _) hj
  have e := exponential t 1 (hi _) hj
  simp only [one_mul] at e
  obtain ⟨hg,eg⟩ := e
  obtain ⟨r,hr,h⟩ := find_level (by fun_prop) (by fun_prop) hf hg
    (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le) hL (by rw [ef,eg]; exact big)
  have hrp := hL.trans_lt hr
  have eq (x : ℝ) : r ≤ exp (t*x) ↔ log r / t ≤ x := by
    rw [div_le_iff₀ ht, mul_comm x, log_le_iff_le_exp hrp]
  refine ⟨log r/t, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ ht.ne',exp_log hrp]
    exact hr
  · simp_rw [eq] at h
    exact h

/-- A single finite exponential moment beyond the critical value
forces a negative half-line, even when the aggregate shift has atoms. -/
theorem half_line {t r : ℝ} (hr : 0 < r) (rootEq : gap μ r = 0) (ht : r < t)
    (hu : ∀ᵐ u ∂μ, 0 < u)
    (hi : ∀ s, Integrable (fun u => exp (s*u)) μ)
    (hj : Integrable (fun z => exp (t*z)) ν) :
    ∃ b, violates μ ν b := by
  have h := gap_decreasing hu hi (show r ∈ Ici 0 from hr.le)
    (show t ∈ Ici 0 from (hr.trans ht).le) ht
  rw [rootEq] at h
  unfold gap at h
  have hm : 0 < moment ν t := integral_exp_pos hj
  obtain ⟨b,_,hb⟩ := tail_test (hr.trans ht) le_rfl hi hj
    (by linarith [mul_lt_mul_of_pos_right (sub_neg.mp h) hm])
  exact ⟨b,hb⟩


lemma gap_estimate (t : ℝ) (hi : ∀ s, Integrable (fun u => exp (s*u)) μ) :
    4 * moment μ t ≤ moment μ (3*t) + 4 := by
  have h : (fun u => 4*exp (t*u)) ≤ fun u => exp (3*t*u) + 4 := by
    intro u
    change 4 * exp (t*u) ≤ exp (3*t*u) + 4
    rw [show 3*t*u = t*u+t*u+t*u by ring, exp_add, exp_add]
    have hz := exp_pos (t*u)
    linarith [mul_nonneg hz.le (sq_nonneg (exp (t*u)-2)), sq_nonneg (exp (t*u)-1)]
  have hx : Integrable (fun u => exp (3*t*u) + 4) μ := (hi _).add (integrable_const _)
  have hm := integral_mono ((hi t).const_mul 4) hx h
  rw [integral_const_mul,integral_add (hi (3*t)) (integrable_const 4),
    integral_const, probReal_univ, one_smul] at hm
  exact hm

omit [IsProbabilityMeasure μ] in
lemma lower {t : ℝ} (ht : 0 < t) (hi : Integrable (fun u => exp (t*u)) μ) (a : ℝ) :
    exp (t*a) * μ.real (Ici a) ≤ moment μ t := by
  have e : {x : ℝ | exp (t*a) ≤ exp (t*x)} = Ici a := by
    ext x
    simp only [mem_setOf, mem_Ici, exp_le_exp, mul_le_mul_iff_right₀ ht]
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun u => (exp_pos _).le) hi (exp (t*a))
  rw [e] at h
  exact h

/-- For any target depth a, a still deeper negative event exists.
No density, smoothness or symmetry assumption on the shift is used. -/
theorem arbitrarily_deep (hi : ∀ t, Integrable (fun u => exp (t*u)) μ)
    (unbounded : ∀ r, 0 < μ.real (Ici r))
    (hj : ∀ t, 0 < t → Integrable (fun z => exp (t*z)) ν)
    (a : ℝ) : ∃ b > a, violates μ ν b := by
  obtain ⟨k,hk⟩ : ∃ k, 0 < ν.real (Ici k) := by
    by_contra! h
    have hz : ∀ n : ℕ, ν (Ici (-(n:ℝ))) = 0 := fun n =>
      (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
        (le_antisymm (h _) measureReal_nonneg)
    have all : (⋃ n : ℕ, Ici (-(n:ℝ))) = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨n,hn⟩ := exists_nat_gt (-x)
      exact mem_iUnion.mpr ⟨n, show -(n:ℝ) ≤ x by linarith⟩
    have hh := measure_iUnion_null hz
    rw [all, measure_univ] at hh
    exact one_ne_zero hh
  let x := max 1 (a + 1 - k)
  let c := μ.real (Ici x)
  let d := ν.real (Ici k)
  have hc : 0 < c := unbounded x
  have hd : 0 < d := hk
  obtain ⟨t,ht,h1,h2⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_exp_atTop.eventually (eventually_gt_atTop (8/c))).and
     (tendsto_exp_atTop.eventually (eventually_gt_atTop (2/(c*d)))))).exists
  have hx : 1 ≤ x := le_max_left _ _
  have hxk : a+1 ≤ x+k := by unfold x; linarith [le_max_right (1:ℝ) (a+1-k)]
  have hm : 8 < moment μ t := calc
    _ < exp t * c := (div_lt_iff₀ hc).mp h1
    _ ≤ exp (t*x) * c := mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (by nlinarith)) hc.le
    _ ≤ _ := lower ht (hi t) x
  have hprod : 2*exp (t*a) < moment μ t * moment ν t := calc
    _ < exp t * (c*d) * exp (t*a) :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ (mul_pos hc hd)).mp h2) (exp_pos _)
    _ = exp (t*(a+1)) * (c*d) := by rw [mul_add, mul_one, exp_add]; ring
    _ ≤ exp (t*(x+k)) * (c*d) := mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxk ht.le)) (by positivity)
    _ = exp (t*x) * c * (exp (t*k)*d) := by rw [mul_add, exp_add]; ring
    _ ≤ _ := mul_le_mul (lower ht (hi t) x) (lower ht (hj t ht) k)
      (by positivity) (by linarith)
  have hn : 0 < moment ν t := integral_exp_pos (hj t ht)
  have hh := mul_le_mul_of_nonneg_right (gap_estimate t hi) hn.le
  have hb : exp (t*a) + 3*(moment μ t * moment ν t) < moment μ (3*t) * moment ν t := by
    linarith [mul_lt_mul_of_pos_right hm hn]
  obtain ⟨b, h, e⟩ := tail_test ht (exp_pos _).le hi (hj t ht) hb
  exact ⟨b, (mul_lt_mul_iff_right₀ ht).mp (exp_lt_exp.mp h), e⟩

#print axioms layer
#print axioms find_level
#print axioms tail_test
#print axioms half_line
#print axioms gap_estimate
#print axioms arbitrarily_deep
end GaussianNoise.TailEvent
