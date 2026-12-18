import TetraStereo.Combinatorics.UniversalMolClarSixFrameRank
import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Small perturbations with algebraically independent real coordinates
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Function
variable {J : Type*} {r : ℝ}

theorem fresh (S : Finset ℂ) (x : ℝ) (p : 0 < r) :
    ∃ y : ℝ, |y - x| < r ∧ ¬ Over S (y : ℂ) := by
  have h := (countable_over S).preimage Complex.ofReal_injective
  obtain ⟨y,v,w⟩ := Metric.dense_iff.mp (h.dense_compl ℝ) x r p
  exact ⟨y,by simpa [Metric.mem_ball,Real.dist_eq] using v,w⟩

def asComplex (f : J → ℝ) (i : J) : ℂ := f i

theorem perturb (S : Finset J) (f : J → ℝ) (p : 0 < r) :
    ∃ g : J → ℝ, Set.InjOn (asComplex g) (S : Set J) ∧
      Indep (S.image (asComplex g)) ∧ ∀ i ∈ S, |g i - f i| < r := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f,by simp,by simpa using empty_indep,by simp⟩
  | @insert i S m ih =>
    obtain ⟨g,u,h,d⟩ := ih
    obtain ⟨y,v,w⟩ := fresh (S.image (asComplex g)) (f i) p
    let a := update g i y
    have z : a i = y := update_self ..
    have e (j) (k : j ∈ S) : a j = g j :=
      update_of_ne (show j ≠ i from fun l => m (l ▸ k)) _ _
    have t : Set.EqOn (asComplex a) (asComplex g) (S : Set J) :=
      fun j k => congrArg Complex.ofReal (e j k)
    have q : asComplex a i = (y : ℂ) := congrArg Complex.ofReal z
    refine ⟨a,?_,?_,?_⟩
    · rw [coe_insert,Set.injOn_insert (s := (S : Set J)) m]
      refine ⟨fun j l k n o => u l n ((t l).symm.trans (o.trans (t n))),?_⟩
      rintro ⟨j,l,o⟩
      exact w (over_mem (mem_image.mpr ⟨j,l,(t l).symm.trans (o.trans q)⟩))
    · rw [image_insert,image_congr t,q]
      exact h.insert w
    intro j l
    rcases mem_insert.mp l with rfl|k
    · rwa [z]
    rw [e j k]
    exact d _ k

assert_kernel_only perturb
end
end TetraStereo.Clar.Six.Frame
