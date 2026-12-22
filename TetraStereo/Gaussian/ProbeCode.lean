import TetraStereo.Gaussian.ProbeIsometry
import TetraStereo.Gaussian.ProbeRational

/-!
# Graviterra — a single arithmetic subspace as a projective code

Every nonzero rational function sends the probe to a half-rank
arithmetic subspace. The image determines precisely its projective
class. Different classes give complementary images at distance one.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Set Function

variable {S : System} {K : Type} [Field K]
  {ρ : RatFunc K →+* AddMonoid.End (Space S)} {X : Set (Space S)}

structure Code (ρ : RatFunc K →+* AddMonoid.End (Space S)) (X : Set (Space S)) : Prop where
  labels : ∀ z, Labeled (ρ z)
  named : Hat.Single X
  half : weight X = 1/2
  equal : ∀ {a b}, a ≠ 0 → b ≠ 0 → Same a b → ρ a '' X = ρ b '' X
  apart : ∀ {a b}, a ≠ 0 → b ≠ 0 → ¬Same a b → Complements (ρ a '' X) (ρ b '' X)

theorem encode {P T : AddMonoid.End (Space S)} (s : Cubic P T ρ)
    (hg : ∀ z, Labeled (ρ z)) (hx : Hat.Single (window P T)) :
    Code ρ (window P T) := by
  have e := add_ranks (mapped (hg RatFunc.X) hx) hx s.test
  rw [same_weight (hg _) (invertible ρ RatFunc.X_ne_zero).1 hx] at e
  exact ⟨hg,hx,by linarith only [e],fun ha hb => (s.compare ha hb).1,
    fun ha hb => (s.compare ha hb).2⟩

namespace Code
variable (c : Code ρ X) {a b : RatFunc K}
include c

theorem image (ha : a ≠ 0) : Hat.Single (ρ a '' X) ∧ weight (ρ a '' X) = 1/2 :=
  ⟨mapped (c.labels _) c.named,(same_weight (c.labels _) (invertible ρ ha).1 c.named).trans c.half⟩

theorem subspace [Module ℚ (Space S)] (ha : a ≠ 0) :
    ∃ L : Submodule ℚ (Space S), (L : Set (Space S)) = ρ a '' X :=
  is_subspace (c.image ha).1

theorem separation (ha : a ≠ 0) (hb : b ≠ 0) (ne : ¬Same a b) :
    dist (ρ a '' X) (ρ b '' X) = 1 :=
  maximal (c.image ha).1 (c.image hb).1 (c.apart ha hb ne)

theorem recover (ha : a ≠ 0) (hb : b ≠ 0) : ρ a '' X = ρ b '' X ↔ Same a b := by
  refine ⟨fun h => ?_,c.equal ha hb⟩
  by_contra ne
  have t := c.separation ha hb ne
  rw [h,dist_eq_zero] at t
  exact zero_ne_one t

theorem metric (ha : a ≠ 0) (hb : b ≠ 0) [Decidable (Same a b)] :
    dist (ρ a '' X) (ρ b '' X) = if Same a b then 0 else 1 := by
  split_ifs with h
  · rw [c.equal ha hb h,dist_eq_zero]
  · exact c.separation ha hb h

theorem intersection (ha : a ≠ 0) (hb : b ≠ 0) [Decidable (Same a b)] :
    weight ((ρ a '' X) ∩ (ρ b '' X)) = if Same a b then 1/2 else 0 := by
  split_ifs with h
  · rw [c.equal ha hb h,inter_self,(c.image hb).2]
  · rw [(c.apart ha hb h).1,weight_zero]

end Code

#print axioms encode
#print axioms Code.image
#print axioms Code.subspace
#print axioms Code.separation
#print axioms Code.recover
#print axioms Code.metric
#print axioms Code.intersection

end Graviterra.Probe
