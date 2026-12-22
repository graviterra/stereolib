import TetraStereo.Engine.RingRotorSplitResponseLawWeak

/-!
# Joint measurability of record, marginal response and Brownian endpoint

The measurable Brownian version agrees at all positive levels on a single
event of probability one. Below and at zero it is set to zero.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {B : ℝ → Ω → ℝ} {c d : ℝ} [IsProbabilityMeasure μ]
open Response.Clock
variable {x : Ω → ℕ → ℝ} {n : Option ℕ} {a : ℝ}

theorem record_meas_scale (a : ℝ) (n : Option ℕ) {s : Ω → ℝ}
    (hs : Measurable s) (hm : ∀ i, Measurable (fun ω => x ω i)) :
    Measurable (fun ω => SplitExit.record a (s ω) (x ω) n) := by
  have hl (l : List ℕ) : Measurable (fun ω => Bridge.info a (exp (-(2*s ω)))
      ((l.map (x ω)).map exp)) := by
    induction l with
    | nil => exact measurable_const
    | cons i l ih =>
      simp only [List.map_cons, Bridge.info, Bridge.step]
      have h := (hm i).exp
      fun_prop
  cases n with
  | some k => exact hl (List.range k)
  | none => exact Measurable.iSup (fun k => hl (List.range k))

theorem record_joint (a : ℝ) (n : Option ℕ)
    (hm : ∀ i, Measurable (fun ω => x ω i)) :
    Measurable (fun p : Ω × ℝ => SplitExit.record a p.2 (x p.1) n) :=
  record_meas_scale a n measurable_snd (fun i => (hm i).comp measurable_fst)

theorem marginal_meas_scale {s : Ω → ℝ} (ha : 0 ≤ a) (hn : Covers 1 n)
    (hs : Measurable s) (hm : ∀ i, Measurable (fun ω => x ω i)) :
    Measurable (fun ω => SplitExit.marginal a (s ω) (x ω) n) := by
  let F := fun (ω : Ω) (z : ℝ) => log (SplitExit.record a z (x ω) n) / 2
  have hd (ω) : HasDerivAt (F ω) (SplitExit.marginal a (s ω) (x ω) n) (s ω) := by
    unfold F
    rw [marginal_eq ha hn]
    simp_rw [← as_record]
    exact (read_shape _ _ _).log_deriv _ (positive ha
      (show SplitExit.walk (x ω) 0 = 0 by simp [SplitExit.walk,SplitExit.word]) hn (exp_pos _))
  let r := fun (j : ℕ) (ω : Ω) => s ω + 1/((j:ℝ)+1)
  have hr (ω) : Tendsto (fun j => r j ω) atTop (𝓝 (s ω)) := by
    simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (s ω)
  have ht (ω) : Tendsto (fun j => r j ω) atTop (𝓝[≠] (s ω)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr ω,Eventually.of_forall fun j =>
      (show s ω < r j ω from lt_add_of_pos_right _ (by positivity)).ne'⟩
  apply measurable_of_tendsto_metrizable (f := fun j ω => slope (F ω) (s ω) (r j ω))
  · intro j
    have h {z : Ω → ℝ} (hz : Measurable z) : Measurable (fun ω => F ω (z ω)) :=
      (record_meas_scale a n hz hm).log.div_const _
    have hj : Measurable (r j) := hs.add_const _
    simp_rw [slope_def_field]
    exact ((h hj).sub (h hs)).div (hj.sub hs)
  exact tendsto_pi_nhds.mpr fun ω => (hd ω).tendsto_slope.comp (ht ω)

theorem marginal_joint (L : ℝ) (ha : 0 ≤ a) (hn : Covers 1 n)
    (hm : ∀ i, Measurable (fun ω => x ω i)) :
    Measurable (fun p : Ω × ℝ => SplitExit.marginal a (p.2*L) (x p.1) n) :=
  marginal_meas_scale ha hn (measurable_snd.mul_const L) (fun i => (hm i).comp measurable_fst)

theorem Process.mark_joint (H : Process μ ℱ B) :
    ∃ D : Ω × ℝ → ℝ, Measurable D ∧
      ∀ᵐ ω ∂μ, ∀ c > 0, D (ω,c) = Extrema.mark (track B ω) c := by
  obtain ⟨Y,hY,he,_⟩ := H.version
  refine ⟨fun p => if 0 < p.2 then (Y p.2 p.1 + 1)/2 else 0,?_,?_⟩
  · have hm : Measurable (fun p : Ω × ℝ => Y p.2 p.1) :=
      hY.meas.comp (measurable_snd.prodMk measurable_fst)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((hm.add_const _).div_const _) measurable_const
  filter_upwards [he] with ω hw
  intro s hs
  rw [if_pos hs,hw s hs,orientation]
  ring

assert_kernel_only record_joint
assert_kernel_only marginal_joint
assert_kernel_only Process.mark_joint
end TetraStereo.Engine.RingSaddle.Wiener
