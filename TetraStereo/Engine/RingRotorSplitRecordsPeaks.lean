import TetraStereo.Engine.RingRotorSplitRecordsTies

/-! # Simultaneous uniqueness of every interior record, with arbitrary horizons -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t u : ℝ} [IsProbabilityMeasure μ]

/-- No record maximum is revisited strictly inside a bounded prefix on
which it is still maximal. The horizon need not be deterministic. -/
def Lone (f : ℝ → ℝ) :=
  ∀ x y T : ℝ, 0 ≤ x → x < y → y < T → (∀ z ∈ Icc 0 T, f z ≤ f x) → f y < f x

omit [IsProbabilityMeasure μ] in
theorem Process.reflected_clock (P : Process μ ℱ B) : Process μ ℱ (-B) := by
  refine ⟨fun ω => by simp [P.start],fun v hv => (P.adapted _ hv).neg,
    fun ω => (P.continuous ω).neg,?_,?_⟩
  · intro x y hx hy
    have hm := (P.meas (hx.trans hy)).sub (P.meas hx)
    rw [show (fun ω => (-B) y ω - (-B) x ω) =
        (fun z : ℝ => -z) ∘ (fun ω => B y ω-B x ω) by ext; simp; ring,
      ← Measure.map_map measurable_neg hm,P.increments x y hx hy,gaussianReal_map_neg,neg_zero]
  · intro x y hx hy Y hY
    simpa only [Function.comp_def,id_eq,Pi.neg_apply,neg_sub_neg,neg_sub] using
      (P.independent x y hx hy Y hY).comp measurable_id (show Measurable (fun r : ℝ => -r) from measurable_neg)

theorem Process.peak_gap (P : Process μ ℱ B) (hs : 0 ≤ s) (ht : s < t) (hu : t < u) :
    ∀ᵐ ω ∂μ, peak B s ω - B t ω ≠ peak atTime (u-t) (afterPath t (P.pathAt 0 ω)) := by
  have ha (w : ℝ) (hw : w ∈ Icc 0 s) : Measurable[ℱ s] (B w) :=
    (P.adapted _ hw.1).mono (ℱ.mono hw.2) le_rfl
  refine P.no_future_tie hs ht (peak_measurable (m := ℱ s) hs ha P.continuous) ?_
  exact peak_measurable (sub_nonneg.mpr hu.le) (fun w hw => visible_all _ hw.1) (fun ω => ω.con)

theorem Process.lone (P : Process μ ℱ B) : ∀ᵐ ω ∂μ, Lone (track B ω) := by
  let I := {p : ℚ × ℚ × ℚ // 0 ≤ (p.1:ℝ) ∧ (p.1:ℝ) < p.2.1 ∧ (p.2.1:ℝ) < p.2.2}
  have hh := ae_all_iff.mpr fun i : I => P.peak_gap i.2.1 i.2.2.1 i.2.2.2
  filter_upwards [hh] with ω he
  intro x y T hx hxy hyT hf
  have hxy' := hx.trans hxy.le
  refine lt_of_le_of_ne (hf y ⟨hxy',hyT.le⟩) fun hy => ?_
  obtain ⟨s,hxs,hsy⟩ := exists_rat_btwn hxy
  obtain ⟨t,hst,hty⟩ := exists_rat_btwn hsy
  obtain ⟨u,hyu,huT⟩ := exists_rat_btwn hyT
  apply he ⟨(s,t,u),hx.trans hxs.le,hst,hty.trans hyu⟩
  have hp : peak B s ω = track B ω x := by
    refine IsGreatest.csSup_eq ⟨⟨x,⟨hx,hxs.le⟩,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hf z ⟨hz.1,hz.2.trans (hsy.trans hyT).le⟩
  change peak B s ω - B t ω = peak atTime ((u:ℝ)-t) (afterPath t (P.pathAt 0 ω))
  rw [hp]
  symm
  have val (w : ℝ) : track atTime (afterPath t (P.pathAt 0 ω)) w =
      track B ω (t+w) - B t ω := by simp [track,atTime,afterPath,Process.pathAt,drift]
  refine IsGreatest.csSup_eq ⟨⟨y-(t:ℝ),⟨by linarith,by linarith⟩,?_⟩,?_⟩
  · rw [val,show (t:ℝ)+(y-t) = y by ring,hy]
  · rintro _ ⟨z,hz,rfl⟩
    rw [val]
    exact sub_le_sub (hf _ ⟨by linarith [hz.1],by linarith [hz.2]⟩) le_rfl

assert_kernel_only Process.lone
end TetraStereo.Engine.RingSaddle.Wiener
