import TetraStereo.Engine.RingRotorSplitBiasNewPSwing
import TetraStereo.Engine.RingRotorSplitLadderContinuous
import TetraStereo.Engine.RingRotorSplitLadderLaw

/-! # The conditional mean number of velocity crossings, at both horizons
This statistic is measurable even when the bath dimension varies. -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

open scoped ENNReal

def expectedTotal (ha : 0 < a) (N : Option ℕ) (S : ℕ → ℝ) (l r u : ℝ) :=
  match N with
  | some n => expectedZeros ha n S l r u
  | none => ∫⁻ ω, Spectral.Mesh.roots (Vary.fullPath (clock ha S) 0 ω) l r ∂Launch.stream

theorem expectedTotal_eq (ha : 0 < a) (S : ℕ → ℝ) {n : Option ℕ}
    (hn : covers 1 n) (u : ℝ) (hd : b < d) :
    expectedTotal ha n S b d u = ENNReal.ofReal (∫ x in b..d, angular (tail ha S 0 n) x) := by
  cases n with
  | some n => exact Vary.fitted_rice ha S (hn n rfl) u hd
  | none => exact (Vary.continuous_rice (clock ha S) 0 (regular ha S hn).2 (Vary.fullPath_both _ _) hd).1

theorem total_meas [MeasurableSpace Ω] {S : Ω → ℕ → ℝ} {n : Option ℕ} (ha : 0 < a) (hn : covers 1 n)
    (hm : ∀ i, Measurable fun ω => S ω i) (hd : b < d) (u : ℝ) :
    Measurable fun ω => expectedTotal ha n (S ω) b d u := by
  simp_rw [fun ω => expectedTotal_eq ha (S ω) hn u hd]
  apply Measurable.ennreal_ofReal
  have hp (i) : Measurable fun p : Ω × ℝ => S p.1 i := (hm i).comp measurable_fst
  have h := slope_eval ha hn hp _ measurable_snd
  have hs : Measurable (fun p : Ω × ℝ => angular (tail ha (S p.1) 0 n) p.2) :=
    (h.mul (measurable_const.sub h)).sqrt.div_const _
  exact (hs.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc b d))).measurable.sub
    (hs.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc d b))).measurable

theorem strictOn.total_limit {f : ℝ → ℝ} {S : ℕ → ℕ → ℝ}
    (h : strictOn f b d) (ha : 0 < a) (ht : Tracks f S L v)
    (hf : Continuous f) (hN : Long N L v) (hd : b < d) (u : ℝ) :
    Tendsto (fun n => expectedTotal ha (N n) (S n) (b*L n) (d*L n) u) atTop
      (𝓝 (ENNReal.ofReal (((marks f b d).1:ℝ)/2))) := by
  apply (ENNReal.tendsto_ofReal (h.angular_limit ha ht hf hN hd.le)).congr'
  filter_upwards [first_covered hN] with n hn
  exact (expectedTotal_eq ha (S n) hn u (mul_lt_mul_of_pos_right hd (ht.scale n))).symm

assert_kernel_only strictOn.total_limit
assert_kernel_only total_meas
end TetraStereo.Engine.RingSaddle.Wiener
