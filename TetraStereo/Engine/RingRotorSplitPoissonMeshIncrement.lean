import TetraStereo.Engine.RingRotorSplitSwitchAtoms

/-!
# Laplace transforms of time increments on a sign grid

The inverse initial discount need not be integrable. We pull it through
conditional expectation only after proving integrability of its product
with the terminal discount. All conditioning levels are deterministic.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {a c d k y z : ℝ}

def increment (B : ℝ → Ω → ℝ) (k a c : ℝ) (ω : Ω) :=
  exp (-((time B c ω - time B a ω) * k^2/2))

omit m in
private theorem inc_eq (B : ℝ → Ω → ℝ) (k a c : ℝ) :
    (discount B k a)⁻¹ * discount B k c = increment B k a c := by
  funext ω
  simp only [Pi.mul_apply,Pi.inv_apply,discount,increment,← exp_neg,← exp_add]
  congr 1
  ring

theorem Process.discount_observed (P : Process μ ℱ B) (k c : ℝ) :
    Measurable[P.history c] (discount B k c) := by
  have ht : Measurable[P.history c] (time B c) :=
    fun _ ha => ⟨P.time_meas c ha,(P.range_stop c).seen.known (P.range_stop c) ha⟩
  exact (((ht.mul measurable_const).div_const _).neg).exp

variable [IsProbabilityMeasure μ]

theorem Process.increment_int (P : Process μ ℱ B) (hac : a ≤ c) (k : ℝ) :
    Integrable (increment B k a c) μ := by
  have hm : Measurable (increment B k a c) :=
    ((((P.time_meas c).sub (P.time_meas a)).mul measurable_const).div_const _).neg.exp
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards [P.path] with ω hw
  have hx : time B a ω ≤ time B c ω := hw.hit_mono hac
  rw [Real.norm_eq_abs,increment,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)) (by norm_num))

theorem Process.increment_step (P : Process μ ℱ B) (hac : a ≤ c)
    (hc : 0 < c) (hd : c < d) (hk : 0 < k) (he : MeasurableSet[P.history c] E)
    (hy : y = -1 ∨ y = 1) (hz : z = -1 ∨ z = 1)
    (hx : ∀ ω ∈ E, orientation B c ω = y) :
    (∫ ω in E ∩ {ω | orientation B d ω = z}, increment B k a d ω ∂μ) =
      ((cosh (k*c/2) / cosh (k*d/2))^2 +
        y*z*(sinh (k*c/2) / sinh (k*d/2))^2)/2 *
        (∫ ω in E, increment B k a c ω ∂μ) := by
  let D := {ω | orientation B d ω = z}
  let K := ((cosh (k*c/2) / cosh (k*d/2))^2 + y*z*(sinh (k*c/2) / sinh (k*d/2))^2)/2
  have hD : MeasurableSet D := measurableSet_eq_fun
    ((P.observed d).mono (P.history_sub d) le_rfl) measurable_const
  have hE := P.history_sub c _ he
  let F := (E ∩ D).indicator (discount B k d)
  let G := E.indicator (fun ω => K * discount B k c ω)
  have hf : Integrable F μ := (P.discount_int d k).indicator (hE.inter hD)
  have hg : Integrable G μ := ((P.discount_int c k).const_mul K).indicator hE
  have hm : Measurable[P.history c] G :=
    (measurable_const.mul (P.discount_observed k c)).indicator he
  have heq : G =ᵐ[μ] μ[F | P.history c] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (P.history_sub c) hf
      (fun _ _ _ => hg.integrableOn) ?_ hm.stronglyMeasurable.aestronglyMeasurable
    intro S hs _
    unfold F G
    rw [setIntegral_indicator hE,setIntegral_indicator (hE.inter hD),integral_const_mul,
      ← inter_assoc]
    exact (P.discount_step hc hd hk (hs.inter he) hy hz (fun ω hω => hx ω hω.2)).symm
  let X := (discount B k a)⁻¹
  have hX : Measurable[P.history c] X :=
    ((P.discount_observed k a).mono (P.history_mono hac) le_rfl).inv
  have hXF : X * F = (E ∩ D).indicator (increment B k a d) := by
    funext ω
    by_cases hω : ω ∈ E ∩ D <;> simp [F,X,hω,← inc_eq]
  have hXG : X * G = E.indicator (fun ω => K * increment B k a c ω) := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [G,X,hω,← inc_eq]
    ring
  have hi : Integrable (X * F) μ := by
    rw [hXF]
    exact (P.increment_int (hac.trans hd.le) k).indicator (hE.inter hD)
  have hh := (condExp_mul_of_stronglyMeasurable_left hX.stronglyMeasurable hi hf).trans
    ((EventuallyEq.refl _ X).mul heq.symm)
  have hu := integral_congr_ae hh
  rw [integral_condExp (P.history_sub c),hXF,hXG,integral_indicator (hE.inter hD),
    integral_indicator hE,integral_const_mul] at hu
  exact hu

assert_kernel_only Process.increment_step
end TetraStereo.Engine.RingSaddle.Wiener
end
