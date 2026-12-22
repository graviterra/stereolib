import TetraStereo.Gaussian.RealDegreeSharp
import Mathlib.Topology.Order.Monotone

/-!
# Graviterra — exact limits on the initial zero interval

If degree m = k+1 is the first atom of the sampled law, write a for
its mass and b for the next mass. Every compatible profile has a last
zero between m and m + b/(a+b). Both endpoints occur.
-/

noncomputable section
namespace Graviterra.RealDegree
open Set ScalarIteration

structure First (p : DegreeLaw) (k : ℕ) : Prop where
  prior : ∀ i < k, p.mass i = 0
  positive : 0 < p.mass k

variable {p : DegreeLaw} {k : ℕ} {f : ℝ → ℝ} (w : First p k)
include w

theorem First.zero : p.transform k = 0 := by
  unfold DegreeLaw.transform
  apply Finset.sum_eq_zero
  intro i hi
  rw [w.prior i (Finset.mem_range.mp hi),mul_zero]

theorem First.cdf : p.cdf k = p.mass k := by
  rw [DegreeLaw.cdf,Finset.sum_range_succ,
    Finset.sum_eq_zero (fun i hi => w.prior i (Finset.mem_range.mp hi)),zero_add]

theorem First.at_next (h : Fits p f) : f (knot (k+1)) = p.mass k := by
  have e := DegreeLaw.step p k
  rw [w.zero,sub_zero,w.cdf] at e
  exact (h.sample _).trans e

theorem First.limit (h : Fits p f) {x : ℝ} (z : f x = 0) :
    x ≤ knot k + share p k := by
  have le : x ≤ knot (k+1) := by
    by_contra! lt
    have e := h.profile.mono lt.le
    rw [z,w.at_next h] at e
    exact w.positive.not_ge e
  have e := h.profile.after (knot (k+1)) x le
  rw [h.following,w.cdf,w.at_next h,z,knot_succ] at e
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg w.positive (p.finite_nonneg (k+1)))
  linarith only [e,share_mass p k]

theorem First.range (h : Fits p f) :
    ∃ x ∈ Icc (knot k) (knot k + share p k), IsGreatest {u | f u = 0} x := by
  have z : f (knot k) = 0 := (h.sample _).trans w.zero
  have cl : IsClosed {u | f u = 0} := isClosed_eq h.profile.continuous continuous_const
  have m := cl.isGreatest_csSup ⟨_,z⟩ ⟨knot k + share p k,fun _ hz => w.limit h hz⟩
  exact ⟨_,⟨m.2 z,w.limit h m.1⟩,m⟩

theorem First.earliest : IsGreatest {u | polygon p u = 0} (knot k) := by
  refine ⟨((polygon_fits p).sample k).trans w.zero,?_⟩
  intro x z
  change polygon p x = 0 at z
  by_contra! lt
  let t := min 1 (x-knot k)
  have pos : 0 < t := lt_min zero_lt_one (sub_pos.mpr lt)
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨pos.le,min_le_left _ _⟩
  have le : knot k + t ≤ x := by
    rw [add_comm]
    exact le_sub_iff_add_le.mp (min_le_right _ _)
  have e := (polygon_fits p).profile.mono le
  rw [z,polygon_chord p k ht,chord,w.zero,w.cdf,zero_add] at e
  exact (mul_pos pos w.positive).not_ge e

theorem First.latest :
    IsGreatest {u | merged p k u = 0} (knot k + share p k) := by
  refine ⟨?_,fun _ z => w.limit (merged_fits p k) z⟩
  have a : hinge (knot k+share p k) (knot k) = share p k := by
    rw [hinge,add_sub_cancel_left,max_eq_left (share_unit p k).1]
  have b : hinge (knot k+share p k) (knot k+1) = 0 :=
    max_eq_right (sub_nonpos.mpr (add_le_add le_rfl (share_unit p k).2))
  change merged p k _ = 0
  rw [merge_formula,polygon_chord p k (share_unit p k),chord,w.zero,w.cdf,a,b,
    add_sub_cancel_left,share_mass,sub_self,max_self]
  ring

theorem First.endpoints :
    let Z := {x | ∃ f, Fits p f ∧ IsGreatest {u | f u = 0} x}
    IsLeast Z (knot k) ∧ IsGreatest Z (knot k + share p k) := by
  refine ⟨⟨⟨_,polygon_fits p,w.earliest⟩,?_⟩,⟨⟨_,merged_fits p k,w.latest⟩,?_⟩⟩
  · rintro x ⟨f,h,m⟩
    exact m.2 ((h.sample k).trans w.zero)
  rintro x ⟨f,h,m⟩
  exact w.limit h m.1

#print axioms First.limit
#print axioms First.range
#print axioms First.earliest
#print axioms First.latest
#print axioms First.endpoints

end Graviterra.RealDegree
end
