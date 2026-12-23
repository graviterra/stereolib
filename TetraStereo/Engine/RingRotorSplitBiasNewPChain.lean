import TetraStereo.Engine.RingRotorSplitResponseBundle
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-! # A partition energy bound for mean-square Lipschitz processes -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Vary.RegularPath

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}

/-- A mean-square Lipschitz curve of measurable observations. -/
structure Control (μ : Measure Ω) (X : ℝ → Ω → ℝ) : Prop where
  meas : ∀ t, Measurable (X t)
  paid : ∀ s t, Integrable (fun w => (X t w-X s w)^2) μ
  bound : ∀ s t, (∫ w, (X t w-X s w)^2 ∂μ) ≤ (t-s)^2

private theorem combine {u v a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : u^2 ≤ a*x) (hv : v^2 ≤ b*y) :
    (u+v)^2 ≤ (a+b)*(x+y) := by
  have he : (2*u*v)^2 ≤ (a*y+b*x)^2 := by
    have h := mul_le_mul hu hv (sq_nonneg _) (mul_nonneg ha hx)
    nlinarith only [h,sq_nonneg (a*y-b*x)]
  have h : 2*u*v ≤ a*y+b*x := le_of_sq_le_sq he (by positivity)
  linarith

theorem Control.chain (h : Control μ X) (F : Finset ℝ)
    (a b : ℝ) (hab : a ≤ b) (hF : ∀ r ∈ F, a < r ∧ r ≤ b) :
    ∃ E : Ω → ℝ, (∀ ω, 0 ≤ E ω) ∧ Integrable E μ ∧ (∫ ω, E ω ∂μ) ≤ b-a ∧
      ∀ s ∈ insert a F, ∀ t ∈ insert a F, s ≤ t →
        ∀ ω, (X t ω - X s ω)^2 ≤ E ω * (t-s) := by
  induction F using Finset.induction_on_min generalizing a with
  | h0 =>
    refine ⟨fun _ => 0,fun _ => le_rfl,integrable_zero _ _ _,?_,?_⟩
    · simp [hab]
    intro s hs t ht _ _
    simp only [Finset.notMem_empty,Finset.mem_insert,or_false] at hs ht
    simp [hs,ht]
  | step c F hc ih =>
    have hac := (hF c (Finset.mem_insert_self ..)).1
    obtain ⟨E,hp,hi,hm,he⟩ := ih c (hF c (Finset.mem_insert_self ..)).2
      (fun t ht => ⟨hc t ht,(hF t (Finset.mem_insert_of_mem ht)).2⟩)
    let D := fun ω => (X c ω-X a ω)^2/(c-a)
    have hd : 0 < c-a := sub_pos.mpr hac
    have hdI : Integrable D μ := (h.paid a c).div_const _
    have hdP (ω) : 0 ≤ D ω := div_nonneg (sq_nonneg _) hd.le
    refine ⟨fun ω => D ω+E ω, fun ω => add_nonneg (hdP _) (hp _),hdI.add hi,?_,?_⟩
    · rw [integral_add hdI hi]
      have he' : (∫ ω, D ω ∂μ) ≤ c-a := by
        rw [show (∫ ω, D ω ∂μ) = (∫ ω, (X c ω-X a ω)^2 ∂μ) / (c-a) from integral_div _ _,
          div_le_iff₀ hd,← sq]
        exact h.bound a c
      linarith
    intro s hs t ht hst ω
    rcases Finset.mem_insert.mp hs with rfl | hsm
    · rcases Finset.mem_insert.mp ht with rfl | ht
      · simp
      have hct : c ≤ t := (Finset.mem_insert.mp ht).elim (fun e => e.ge) fun h' => (hc t h').le
      have hc' : (X c ω - X s ω)^2 ≤ D ω * (c-s) :=
        le_of_eq (div_mul_cancel₀ _ hd.ne').symm
      have hu := combine (hdP ω) (hp ω) hd.le (sub_nonneg.mpr hct) hc'
        (he c (Finset.mem_insert_self ..) t ht hct ω)
      simpa only [sub_add_sub_cancel',sub_add_sub_cancel] using hu
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact False.elim ((hF s hsm).1.not_ge hst)
    exact (he s hsm t ht hst ω).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (hdP ω)) (sub_nonneg.mpr hst))

assert_kernel_only Control.chain
end TetraStereo.Engine.RingSaddle.Vary.RegularPath
