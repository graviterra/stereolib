import TetraStereo.Engine.RingRotorSplitMarkedRank

/-! # Measurable response and derivatives evaluated at a random level -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology TopologicalSpace
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Response Classical
variable {b d : ℝ}

open Inverse

variable {Ω : Type*} [MeasurableSpace Ω] {a : ℝ}
  {S : Ω → ℕ → ℝ} {N : Option ℕ}

private theorem diff_eval {F : Ω → ℝ → ℝ} (hd : ∀ ω x, DifferentiableAt ℝ (F ω) x)
    (hm : ∀ z : Ω → ℝ, Measurable z → Measurable fun ω => F ω (z ω))
    (s : Ω → ℝ) (hs : Measurable s) :
    Measurable (fun ω => deriv (F ω) (s ω)) := by
  let r := fun (j : ℕ) (ω : Ω) => s ω + 1/((j:ℝ)+1)
  have hr (ω) : Tendsto (fun j => r j ω) atTop (𝓝 (s ω)) := by
    simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (s ω)
  have ht (ω) : Tendsto (fun j => r j ω) atTop (𝓝[≠] (s ω)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr ω,Eventually.of_forall fun j =>
      (show s ω < r j ω from lt_add_of_pos_right _ (by positivity)).ne'⟩
  apply measurable_of_tendsto_metrizable (f := fun j ω => _root_.slope (F ω) (s ω) (r j ω))
  · intro j
    have hj : Measurable (r j) := hs.add_const _
    simp_rw [slope_def_field]
    exact ((hm _ hj).sub (hm _ hs)).div (hj.sub hs)
  exact tendsto_pi_nhds.mpr fun ω => (hd ω _).hasDerivAt.tendsto_slope.comp (ht ω)

theorem tail_eval (ha : 0 < a) (hm : ∀ i, Measurable fun ω => S ω i)
    (N : Option ℕ) {s : Ω → ℝ} (hs : Measurable s) :
    Measurable (fun ω => tail ha (S ω) 0 N (s ω)) := by
  have h (n i : ℕ) : Measurable (fun ω => window (clock ha (S ω)) i n (s ω)) := by
    induction n generalizing i with
    | zero => exact measurable_const
    | succ n ih =>
      simp only [window,Inverse.add,clock,Bridge.step]
      have hx := ((hm (i+1)).sub (hm i)).exp
      have hi := ih (i+1)
      unfold clock at hi
      fun_prop
  cases N with
  | some n => exact h _ _
  | none => exact Measurable.iSup (fun n => h n 0)

theorem slope_eval (ha : 0 < a) (hn : covers 1 N) (hm : ∀ i, Measurable fun ω => S ω i)
    (s : Ω → ℝ) (hs : Measurable s) :
    Measurable (fun ω => slope (tail ha (S ω) 0 N) (s ω)) := by
  apply diff_eval (F := fun ω => energy (tail ha (S ω) 0 N)) _ _ s hs
  · intro ω x
    have h := (regular ha (S ω) hn).2
    exact (energy_analytic h.analytic h.positive x).differentiableAt
  intro z hz
  exact (tail_eval ha hm N (hs := (hz.const_mul (-2)).exp)).log.div_const 2

theorem velocity_eval (ha : 0 < a) (hn : covers 1 N) (hm : ∀ i, Measurable fun ω => S ω i)
    (s : Ω → ℝ) (hs : Measurable s) :
    Measurable (fun ω => deriv (slope (tail ha (S ω) 0 N)) (s ω)) :=
  diff_eval (F := fun ω => slope (tail ha (S ω) 0 N))
    (fun ω x => ((regular ha (S ω) hn).2.analytic_slope x).differentiableAt)
    (slope_eval ha hn hm) s hs

theorem mass_meas (ha : 0 < a) (hn : covers 1 N) (hm : ∀ i, Measurable fun ω => S ω i)
    (b d : ℝ) (v : Bool) :
    Measurable fun ω => ∫ t in b..d, signal v (tail ha (S ω) 0 N) t := by
  have hs : Measurable (fun p : Ω × ℝ => signal v (tail ha (S p.1) 0 N) p.2) := by
    have hp (i) : Measurable fun p : Ω × ℝ => S p.1 i := (hm i).comp measurable_fst
    cases v
    · have h := slope_eval ha hn hp _ measurable_snd
      exact ((h.const_mul 2).mul (measurable_const.sub h))
    exact (velocity_eval ha hn hp _ measurable_snd).abs
  exact (hs.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc b d))).measurable.sub
    (hs.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc d b))).measurable

assert_kernel_only velocity_eval
assert_kernel_only mass_meas
end TetraStereo.Engine.RingSaddle.Profile.Block
