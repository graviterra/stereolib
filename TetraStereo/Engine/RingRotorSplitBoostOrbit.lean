import TetraStereo.Engine.RingRotorSplitBoostCenter

/-! # Boost blindness of the entire centered numerical trajectory -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Missing Missing.OU Split Launch.FiniteShift

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (C : Cluster I J)
namespace Cluster

def boost (x : Phase (I × J)) (d : ℝ) := (x.1, C.shift x.2 (Real.sqrt C.M * d))

structure Invariant (C : Cluster I J) (S : Schedule (I × J)) : Prop where
  before : ∀ n z b, S.before n (C.shift z b) = S.before n z
  after : ∀ n z b, S.after n (C.shift z b) = S.after n z
  common : ∀ n, ∃ c, ∀ p, S.decay p n = c

variable {C} {S : Schedule (I × J)} (H : C.Invariant S)
include H
omit [Nonempty I] in
theorem orbit (x : Phase (I × J)) (d : ℝ) (w : Kicks (I × J)) (n : ℕ) :
    ∃ a b, S.orbit (C.boost x d) w n =
      (C.shift (S.orbit x w n).1 a, C.shift (S.orbit x w n).2 b) := by
  induction n with
  | zero =>
    refine ⟨0,Real.sqrt C.M * d,?_⟩
    simp [Schedule.orbit,boost]
    funext p
    simp [shift]
  | succ n ih =>
    obtain ⟨a,b,he⟩ := ih
    obtain ⟨c,hc⟩ := H.common n
    let z := S.orbit x w n
    let z' := (C.shift z.1 a,C.shift z.2 b)
    let W := fun p => w (p,n)
    let v := a + S.a n*b + S.b n*(c*b)
    have hq : (S.step n z' W).1 = C.shift (S.step n z W).1 v := by
      funext p
      simp only [z',Schedule.step,Schedule.speed,H.before,shift,hc,v]
      ring
    refine ⟨v,c*b,?_⟩
    rw [Schedule.orbit,he,Schedule.orbit]
    refine Prod.ext hq ?_
    funext p
    have hv (y) : (S.step n y W).2 p =
        S.decay p n * S.speed n y p + S.noise p n * W p + S.after n (S.step n y W).1 p := rfl
    change (S.step n z' W).2 p = C.shift (S.step n z W).2 (c*b) p
    rw [hv,hq,H.after,shift,hv]
    simp only [z',Schedule.speed,H.before,shift,hc]
    ring

theorem numerical_erased (hr : S.Regular) (x : Phase (I × J)) (d : ℝ) :
    (S.law (C.boost x d)).map (fun r n => C.relative (r n)) =
      (S.law x).map (fun r n => C.relative (r n)) := by
  have hm : Measurable (fun (r : ℕ → I × J → ℝ) n => C.relative (r n)) :=
    measurable_pi_lambda _ fun n => C.measurable_relative.comp (measurable_pi_apply n)
  rw [Schedule.law,Schedule.law,Measure.map_map hm (S.measurable_positions _ hr),
    Measure.map_map hm (S.measurable_positions _ hr)]
  apply C.erased
  intro w n
  obtain ⟨a,_,ha⟩ := orbit H x d w (n+1)
  exact ⟨a,congrArg Prod.fst ha⟩

assert_kernel_only orbit
assert_kernel_only numerical_erased

end Cluster

end TetraStereo.Engine.RingSaddle.Boost
