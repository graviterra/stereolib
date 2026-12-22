import TetraStereo.Engine.RingRotorSplitPoissonBiasModel

/-!
# Opposite-tilt layer identity

With the terminal likelihood at drift k, multiply by exp(−2k times
the stopped upper record). This reverses the drift exactly on the upper
endpoint. On the lower endpoint the extra factor is exp(−2kc).
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {c x k : ℝ} {ω : Ω}

def oppositeLayer (B : ℝ → Ω → ℝ) (k c x : ℝ) (ω : Ω) :=
  if x < topAt B c ω then densityLayer (2*k) x * terminal B k c ω else 0

def oppositeWeight (B : ℝ → Ω → ℝ) (k c : ℝ) (ω : Ω) :=
  exp (-(2*k) * topAt B c ω) * terminal B k c ω

theorem opposite_antiderivative (hc : 0 < c) (hk : k ≠ 0) :
    (∫ x in (0:ℝ)..c, densityLayer (2*k) x *
      ((exp (2*k*c)-exp (2*k*x))/(exp (2*k*c)-1))) = (2*k*c)/(exp (2*k*c)-1) - 1 := by
  let F := fun x : ℝ => (exp (2*k*c)*exp (-(2*k)*x)+2*k*x)/(exp (2*k*c)-1)
  have hf (x : ℝ) : HasDerivAt F (densityLayer (2*k) x *
      ((exp (2*k*c)-exp (2*k*x))/(exp (2*k*c)-1))) x := by
    have hd := (((((hasDerivAt_id' x).const_mul (-(2*k))).exp).const_mul (exp (2*k*c))).add
      ((hasDerivAt_id' x).const_mul (2*k))).div_const (exp (2*k*c)-1)
    convert hd using 1
    unfold densityLayer
    rw [neg_mul (2*k) x,exp_neg]
    field_simp
    ring
  have hD : exp (2*k*c)-1 ≠ 0 := sub_ne_zero.mpr (by
    rw [Ne,exp_eq_one_iff]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hk) hc.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hf x)
    (Continuous.intervalIntegrable (by unfold densityLayer; fun_prop) _ _)]
  unfold F
  rw [← exp_add,show 2*k*c + -(2*k)*c = 0 by ring]
  simp only [mul_zero,exp_zero,mul_one,add_zero]
  field_simp
  ring

theorem Process.opposite_path (H : Process μ ℱ B) (hc : 0 ≤ c) (k : ℝ)
    (hp : Extrema.Path (track B ω)) :
    (∫ x in (0:ℝ)..c, oppositeLayer B k c x ω) = oppositeWeight B k c ω - terminal B k c ω := by
  let X := topAt B c ω
  have hx : X ∈ Icc 0 c := H.top_mem hc hp
  have he : (fun x => oppositeLayer B k c x ω) =
      (Iio X).indicator (fun x => densityLayer (2*k) x * terminal B k c ω) := by
    funext x
    simp [indicator,oppositeLayer,X]
  have hs : Ioc (0:ℝ) c ∩ Iio X = Ioo 0 X := by
    ext u
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hx.2⟩,h.2⟩⟩
  have hf (x : ℝ) : HasDerivAt (fun y => exp (-(2*k)*y)) (densityLayer (2*k) x) x := by
    simpa only [densityLayer,mul_one,one_mul,mul_comm] using ((hasDerivAt_id' x).const_mul (-(2*k))).exp
  rw [intervalIntegral.integral_of_le hc,he,setIntegral_indicator measurableSet_Iio,hs,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => exp (-(2*k)*y)) (fun x _ => hf x)
      (Continuous.intervalIntegrable (by unfold densityLayer; fun_prop) _ _),
    mul_zero,exp_zero,oppositeWeight]
  unfold X
  ring


variable [IsProbabilityMeasure μ]

theorem Process.opposite_mean (H : Process μ ℱ B) (hc : 0 < c) (hx : x ∈ Icc 0 c)
    (hk : k ≠ 0) :
    (∫ ω, oppositeLayer B k c x ω ∂μ) = densityLayer (2*k) x *
      ((exp (2*k*c)-exp (2*k*x))/(exp (2*k*c)-1)) := by
  have he : oppositeLayer B k c x = (over B c x).indicator
      (fun ω => densityLayer (2*k) x * terminal B k c ω) := by
    funext ω
    simp only [over,indicator,oppositeLayer,mem_setOf_eq]
  have hm : MeasurableSet (over B c x) := measurableSet_lt measurable_const (H.high_meas c)
  rw [he,integral_indicator hm,integral_const_mul,H.tilted_tail hc hx hk]

theorem Process.opposite_integrable (H : Process μ ℱ B) (hc : 0 < c) (k : ℝ) :
    Integrable (Function.uncurry (oppositeLayer B k c)) ((volume.restrict (uIoc 0 c)).prod μ) := by
  have hm : Measurable (topAt B c) := H.high_meas c
  have he : Function.uncurry (oppositeLayer B k c) =
      {p : ℝ × Ω | p.1 < topAt B c p.2}.indicator
        (fun p => densityLayer (2*k) p.1 * terminal B k c p.2) := by
    funext p
    simp only [Function.uncurry,oppositeLayer,indicator,mem_setOf_eq]
  rw [he]
  have hi : IntervalIntegrable (densityLayer (2*k)) volume 0 c :=
    Continuous.intervalIntegrable (by unfold densityLayer; fun_prop) _ _
  rw [intervalIntegrable_iff] at hi
  exact (hi.mul_prod (H.term_int hc.le k)).indicator
    (measurableSet_lt measurable_fst (hm.comp measurable_snd))

theorem Process.opposite_transform (H : Process μ ℱ B) (hc : 0 < c) (hk : k ≠ 0) :
    Integrable (oppositeWeight B k c) μ ∧
      (∫ ω, oppositeWeight B k c ω ∂μ) = (2*k*c)/(exp (2*k*c)-1) := by
  have hi := H.opposite_integrable hc k
  have hf := intervalIntegral_integral_swap hi
  have hl : (∫ x in (0:ℝ)..c, ∫ ω, oppositeLayer B k c x ω ∂μ) =
      ∫ x in (0:ℝ)..c, densityLayer (2*k) x * ((exp (2*k*c)-exp (2*k*x))/(exp (2*k*c)-1)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hc.le]
    exact fun _ hx => H.opposite_mean hc hx hk
  rw [uIoc_of_le hc.le] at hi
  have hj : Integrable (fun ω => ∫ x in (0:ℝ)..c, oppositeLayer B k c x ω) μ := by
    simp_rw [intervalIntegral.integral_of_le hc.le]
    exact hi.integral_prod_right
  have hq : Integrable (oppositeWeight B k c) μ :=
    (hj.add (H.term_int hc.le k)).congr (H.path.mono (fun ω hp => by
      rw [Pi.add_apply,H.opposite_path hc.le k hp,sub_add_cancel]))
  rw [hl,opposite_antiderivative hc hk,
    integral_congr_ae (H.path.mono fun _ hp => H.opposite_path hc.le k hp),
    integral_sub hq (H.term_int hc.le k),H.term_mean hc.le] at hf
  exact ⟨hq,sub_left_inj.mp hf.symm⟩

assert_kernel_only Process.opposite_transform
end TetraStereo.Engine.RingSaddle.Wiener

end
