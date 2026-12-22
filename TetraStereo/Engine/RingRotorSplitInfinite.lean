import TetraStereo.Engine.RingRotorSplitSimulation
import Mathlib.Probability.Martingale.Convergence

/-! # Limit experiment on the countable position record
A reference likelihood and its reciprocal suffice for the score limit.
The filtration has a zero-padded prefix at every length, including zero.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

def cut (n : ℕ) (y : Record) : Record := fun i => if i < n then y i else 0

@[fun_prop] theorem cut_meas (n : ℕ) : Measurable (cut n) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i < n
  · simpa [cut,h] using (measurable_pi_apply i : Measurable fun y : Record => y i)
  · simp only [cut, if_neg h]
    exact measurable_const

def history : Filtration ℕ (inferInstanceAs (MeasurableSpace Record)) where
  seq n := MeasurableSpace.comap (cut n) inferInstance
  mono' i j hij := by
    have he : cut i = cut i ∘ cut j := by
      funext y n
      by_cases h : n < i
      · simp [cut,h,h.trans_le hij]
      · simp [cut,h]
    dsimp only
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (cut_meas i).comap_le
  le' i := (cut_meas i).comap_le

theorem history_all : (⨆ n, history n) = (inferInstanceAs (MeasurableSpace Record)) := by
  refine le_antisymm (iSup_le history.le) ?_
  change (⨆ i : ℕ, MeasurableSpace.comap (fun y : Record => y i)
    (inferInstanceAs (MeasurableSpace ℝ))) ≤ _
  refine iSup_le fun i => le_trans ?_ (le_iSup history (i+1))
  have h : (fun y : Record => y i) = (fun y : Record => y i) ∘ cut (i+1) := by
    funext y
    simp [cut]
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le

variable {P : ℝ → Measure Record} [∀ d, IsProbabilityMeasure (P d)]
  {s : ℕ → Record → ℝ} {j : ℕ → ℝ} {J : ℝ}

def prefixes (P : ℝ → Measure Record) (s : ℕ → Record → ℝ) (j : ℕ → ℝ) :=
  ∀ n, GaussianExperiment (fun d => (P d).map (cut n)) (s n) (j n)

def lr (P : ℝ → Measure Record) (d : ℝ) (y : Record) :=
  ((P d).rnDeriv (P 0) y).toReal

theorem lr_int (P : ℝ → Measure Record) [∀ d, IsProbabilityMeasure (P d)] (d : ℝ) :
    Integrable (lr P d) (P 0) :=
  integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top _ _).ne


theorem prefixes.limit_lr (h : prefixes P s j) {d : ℝ} (hd : P d ≪ P 0) :
    ∀ᵐ y ∂P 0, Tendsto (fun n => (tilt d (j n) (s n (cut n y))).toReal)
      atTop (𝓝 (lr P d y)) := by
  let f := fun n y => tilt d (j n) (s n (cut n y))
  have hm (n : ℕ) : Measurable[history n] (f n) :=
    ((tilt_meas d _).comp (h n).meas).comp (Measurable.of_comap_le le_rfl)
  have ht (n : ℕ) (U : Set Record) (hu : MeasurableSet[history n] U) :
      ∫⁻ y in U, f n y ∂P 0 = P d U := by
    obtain ⟨V,hV,rfl⟩ := hu
    rw [← Measure.map_apply (cut_meas n) hV, (h n).density d, withDensity_apply _ hV,
      setLIntegral_map (f := fun y => tilt d (j n) (s n y)) hV ((tilt_meas ..).comp (h n).meas) (cut_meas n)]
  have hi (n : ℕ) : Integrable (fun y => (f n y).toReal) (P 0) := by
    apply integrable_toReal_of_lintegral_ne_top ((hm n).mono (history.le n) le_rfl).aemeasurable
    have he := ht n univ MeasurableSet.univ
    rw [setLIntegral_univ, measure_univ] at he
    exact he.trans_ne ENNReal.one_ne_top
  have hall (n : ℕ) : (fun y => (f n y).toReal) =ᵐ[P 0] (P 0)[lr P d | history n] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq (history.le n) (lr_int P d)
      (fun _ _ _ => (hi n).integrableOn) _ (hm n).ennreal_toReal.stronglyMeasurable.aestronglyMeasurable
    intro U hU _
    have hu := history.le n U hU
    unfold lr
    rw [integral_toReal (((hm n).mono (history.le n) le_rfl).aemeasurable)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ht n U hU,
      integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable
        (ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _)), ← withDensity_apply _ hu,
      Measure.withDensity_rnDeriv_eq _ _ hd]
  have hl := (lr_int P d).tendsto_ae_condExp (ℱ := history) (by
    rw [history_all]; exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable)
  filter_upwards [hl, ae_all_iff.mpr hall] with y hy he
  exact hy.congr' (Eventually.of_forall fun n => (he n).symm)


def terminal (P : ℝ → Measure Record) (J : ℝ) (y : Record) := Real.log (lr P 1 y) + J/2

omit [∀ d, IsProbabilityMeasure (P d)] in
theorem terminal_meas : Measurable (terminal P J) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal.log.add_const _

theorem prefixes.limit_score (h : prefixes P s j) (hj : Tendsto j atTop (𝓝 J))
    (ha : P 1 ≪ P 0) (hb : P 0 ≪ P 1) :
    ∀ᵐ y ∂P 0, Tendsto (fun n => s n (cut n y)) atTop (𝓝 (terminal P J y)) := by
  filter_upwards [h.limit_lr ha, Measure.rnDeriv_pos' hb,
    Measure.rnDeriv_lt_top (P 1) (P 0)] with y hy hp hf
  have hr : 0 < lr P 1 y := ENNReal.toReal_pos hp.ne' hf.ne
  simpa [tilt, ENNReal.toReal_ofReal (Real.exp_pos _).le, terminal] using
    (hy.log hr.ne').add (hj.div_const 2)

theorem prefixes.limit_density (h : prefixes P s j) (hj : Tendsto j atTop (𝓝 J))
    (ha : ∀ d, P d ≪ P 0) (hb : P 0 ≪ P 1) (d : ℝ) :
    P d = (P 0).withDensity (fun y => tilt d J (terminal P J y)) := by
  have he : (P d).rnDeriv (P 0) =ᵐ[P 0] (fun y => tilt d J (terminal P J y)) := by
    filter_upwards [h.limit_score hj (ha _) hb, h.limit_lr (ha d),
      Measure.rnDeriv_lt_top (P d) (P 0)] with y hy hl hf
    simp only [tilt, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hl
    have heq := tendsto_nhds_unique hl
      (Real.continuous_exp.continuousAt.tendsto.comp ((hy.const_mul d).sub ((hj.const_mul (d^2)).div_const 2)))
    rw [tilt, ← heq, lr, ENNReal.ofReal_toReal hf.ne]
  rw [← withDensity_congr_ae he, Measure.withDensity_rnDeriv_eq _ _ (ha d)]


theorem prefixes.experiment (h : prefixes P s j) (hj : Tendsto j atTop (𝓝 J))
    (ha : ∀ d, P d ≪ P 0) (hb : P 0 ≪ P 1) :
    GaussianExperiment P (terminal P J) J := by
  refine ⟨ge_of_tendsto hj (Eventually.of_forall fun n => (h n).nonneg),
    terminal_meas, h.limit_density hj ha hb, ?_⟩
  intro d
  apply Measure.ext_of_charFun
  funext t
  let f := fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  have hs (n : ℕ) : Measurable (fun y => s n (cut n y)) := (h n).meas.comp (cut_meas n)
  have ht : Tendsto (fun n => charFun ((P d).map fun y => s n (cut n y)) t) atTop
      (𝓝 (charFun ((P d).map (terminal P J)) t)) := by
    simp only [charFun_apply_real]
    change Tendsto (fun n => ∫ x, f x ∂(P d).map (fun y => s n (cut n y))) atTop
      (𝓝 (∫ x, f x ∂(P d).map (terminal P J)))
    simp only [integral_map (hs _).aemeasurable hf.aestronglyMeasurable,
      integral_map terminal_meas.aemeasurable hf.aestronglyMeasurable]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => (hf.measurable.comp (hs n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun y => by
        unfold f
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

    · filter_upwards [(ha d).ae_le (h.limit_score hj (ha 1) hb)] with y hy
      exact hf.continuousAt.tendsto.comp hy
  have he (n : ℕ) : (P d).map (fun y => s n (cut n y)) =
      gaussianReal (j n*d) (j n).toNNReal := by
    rw [← (h n).statistic d, Measure.map_map (h n).meas (cut_meas n)]
    rfl
  simp_rw [he] at ht
  have hc : Continuous (fun x : ℝ => charFun (gaussianReal (x*d) x.toNNReal) t) := by
    simp_rw [charFun_gaussianReal]
    fun_prop
  exact tendsto_nhds_unique ht (hc.continuousAt.tendsto.comp hj)

end TetraStereo.Engine.RingSaddle.Launch
