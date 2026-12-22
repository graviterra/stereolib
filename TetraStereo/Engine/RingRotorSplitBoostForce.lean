import TetraStereo.Engine.RingRotorSplitBoostFirstLaw

/-! # Additive kinetic Langevin dynamics with translation-invariant interactions -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Missing Missing.OU Split Launch.FiniteShift

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (C : Cluster I J)
namespace Cluster

abbrev Orbit (I J : Type) := ℝ → Phase (I × J)
abbrev Bath (I J : Type) := ℝ → I × J → ℝ
abbrev Force (I J : Type) := (I × J → ℝ) → I × J → ℝ

/-- Friction and noise amplitudes are normalized to one. All positions and
velocities in the kinetic equation are mass-weighted. -/
structure Dynamics (F : Force I J) (x : Phase (I × J)) (W : Bath I J)
    (Z : Orbit I J) : Prop where
  continuous : Continuous Z
  integrable : ∀ t ≥ 0, ∀ p, IntervalIntegrable (fun s => F (Z s).1 p) volume 0 t
  position : ∀ t ≥ 0, ∀ p, (Z t).1 p = x.1 p + ∫ s in (0:ℝ)..t, (Z s).2 p
  velocity : ∀ t ≥ 0, ∀ p, (Z t).2 p = x.2 p + W t p +
    (∫ s in (0:ℝ)..t, F (Z s).1 p) - ∫ s in (0:ℝ)..t, (Z s).2 p

def add (Z : Orbit I J) (g : Path) (t : ℝ) : Phase (I × J) :=
  (C.shift (Z t).1 (g t).1,C.shift (Z t).2 (g t).2)

def translateBath (W : Bath I J) (w : ℝ → ℝ) (t : ℝ) := C.shift (W t) (w t)

def along (F : Force I J) := ∀ z a, F (C.shift z a) = F z

omit [Nonempty I] in
theorem superpose {F : Force I J} {x : Phase (I × J)} {W : Bath I J} {Z : Orbit I J}
    {w : ℝ → ℝ} {d : ℝ} {g : Path} (hF : C.along F) (h : Dynamics F x W Z)
    (hg : Solution (0,Real.sqrt C.M*d) w g) :
    Dynamics F (C.boost x d) (C.translateBath W w) (C.add Z g) := by
  have he (t : ℝ) (p : I × J) :
      (∫ s in (0:ℝ)..t, (C.add Z g s).2 p) =
       (∫ s in (0:ℝ)..t, (Z s).2 p) + C.axis p * ∫ s in (0:ℝ)..t, (g s).2 := by
    have hc : Continuous (fun s => (Z s).2 p) := (continuous_apply p).comp h.continuous.snd
    have hd : Continuous (fun s => C.axis p * (g s).2) := continuous_const.mul hg.cont.snd
    simp only [add,shift]
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  have hq (s : ℝ) : F (C.add Z g s).1 = F (Z s).1 := hF _ _
  refine ⟨?_,fun t ht p => ?_,fun t ht p => ?_,fun t ht p => ?_⟩
  · have hc := h.continuous
    have hd := hg.cont
    exact (continuous_pi fun p => ((continuous_apply p).comp hc.fst).add
      (continuous_const.mul hd.fst)).prodMk (continuous_pi fun p =>
      ((continuous_apply p).comp hc.snd).add (continuous_const.mul hd.snd))
  · simp_rw [hq]
    exact h.integrable t ht p
  · rw [he]
    simp only [add,shift,boost,h.position t ht,hg.position t ht]
    ring
  · rw [he]
    simp_rw [hq]
    simp only [add,shift,boost,translateBath,h.velocity t ht,hg.velocity t ht]
    ring

assert_kernel_only superpose

end Cluster

end TetraStereo.Engine.RingSaddle.Boost
