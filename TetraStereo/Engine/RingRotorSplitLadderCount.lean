import TetraStereo.Engine.RingRotorSplitLadderRice

/-! # The conditional mean number of velocity crossings, given the clock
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

def expectedZeros (ha : 0 < a) (n : ℕ) (S : ℕ → ℝ) (l r u : ℝ) :=
  ∫⁻ ω, Spectral.Mesh.roots (Vary.deviation (Inverse.segment (clock ha S) 0 n) u ω) l r ∂Launch.bath n

theorem zeros_meas [MeasurableSpace Ω] {S : Ω → ℕ → ℝ} {n : ℕ} (ha : 0 < a) (hn : 0 < n)
    (hm : ∀ i, Measurable fun ω => S ω i) (hd : b < d) (u : ℝ) :
    Measurable fun ω => expectedZeros ha n (S ω) b d u := by
  simp_rw [expectedZeros,fun ω => Vary.fitted_rice ha (S ω) hn u hd]
  apply Measurable.ennreal_ofReal
  have hp (i) : Measurable fun p : Ω × ℝ => S p.1 i := (hm i).comp measurable_fst
  have hc : covers 1 (some n) := by rintro m he; cases he; exact hn
  have h := slope_eval ha hc hp _ measurable_snd
  have hs : Measurable (fun p : Ω × ℝ => angular (tail ha (S p.1) 0 (some n)) p.2) :=
    (h.mul (measurable_const.sub h)).sqrt.div_const _
  exact (hs.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc b d))).measurable.sub
    (hs.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc d b))).measurable

theorem strictOn.fitted_limit {f : ℝ → ℝ} {S : ℕ → ℕ → ℝ} {m : ℕ → ℕ}
    (h : strictOn f b d) (ha : 0 < a) (ht : Tracks f S L v)
    (hf : Continuous f) (hN : Long (fun n => some (m n)) L v) (hd : b < d) (u : ℝ) :
    Tendsto (fun n => expectedZeros ha (m n) (S n) (b*L n) (d*L n) u) atTop
      (𝓝 (ENNReal.ofReal (((marks f b d).1:ℝ)/2))) := by
  apply (ENNReal.tendsto_ofReal (h.angular_limit ha ht hf hN hd.le)).congr'
  filter_upwards [first_covered hN] with n hn
  exact (Vary.fitted_rice ha (S n) (hn _ rfl) u (mul_lt_mul_of_pos_right hd (ht.scale n))).symm

assert_kernel_only strictOn.fitted_limit
assert_kernel_only zeros_meas
end TetraStereo.Engine.RingSaddle.Wiener
