import TetraStereo.Combinatorics.UniversalMolClarSixRankDependence

/-! # Generic coordinates can be chosen independently over the code
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Frame Function

variable {I : Type*} {B : Finset ℂ} {r : ℝ}

theorem perturb_over (b : Indep B) (S : Finset I) (f : I → ℝ) (p : 0 < r) :
    ∃ g : I → ℝ, Indep (B ∪ S.image (asComplex g)) ∧
      (B ∪ S.image (asComplex g)).card = B.card + S.card ∧
      ∀ i ∈ S, |g i - f i| < r := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f,by simpa using b,by simp,by simp⟩
  | @insert i S m ih =>
    obtain ⟨g,h,u,d⟩ := ih
    obtain ⟨y,v,w⟩ := fresh (B ∪ S.image (asComplex g)) (f i) p
    let a := update g i y
    have z : a i = y := update_self ..
    have e (j) (k : j ∈ S) : a j = g j :=
      update_of_ne (show j ≠ i from fun l => m (l ▸ k)) _ _
    have t : Set.EqOn (asComplex a) (asComplex g) (S : Set I) :=
      fun j k => congrArg Complex.ofReal (e j k)
    have q : asComplex a i = (y : ℂ) := congrArg Complex.ofReal z
    refine ⟨a,?_,?_,?_⟩
    · rw [image_insert,image_congr t,q,union_insert]
      exact h.insert w
    · rw [image_insert,image_congr t,q,union_insert,
        card_insert_of_notMem (fun g => w (over_mem g)),u,card_insert_of_notMem m,Nat.add_assoc]
    intro j l
    rcases mem_insert.mp l with rfl|k
    · rwa [z]
    rw [e j k]
    exact d _ k

variable [Fintype I]

def Generic (B : Finset ℂ) (g : I → ℝ) :=
  Indep (B ∪ entries (asComplex g)) ∧
    (B ∪ entries (asComplex g)).card = B.card + Fintype.card I

theorem generic_dense (b : Indep B) : Dense {g : I → ℝ | Generic B g} := by
  apply Metric.dense_iff.mpr
  intro f r p
  obtain ⟨g,h,t,a⟩ := perturb_over b univ f p
  refine ⟨g,?_,⟨h,by simpa [entries] using t⟩⟩
  change dist g f < r
  exact (dist_pi_lt_iff p).mpr fun i => by simpa [Real.dist_eq] using a i (mem_univ _)

assert_kernel_only generic_dense
end
end TetraStereo.Clar.Six.Rank
