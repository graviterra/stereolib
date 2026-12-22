import TetraStereo.Gaussian.ProbeCode

/-!
# Graviterra — exact robustness and distance from the old observations

An arbitrary arithmetic observation of error strictly below one half
determines at most one projective class. At equality the zero subspace
fits every class. Every label fixed by the shear is at least a half
unit from every codeword, and zero attains that lower bound.
-/

noncomputable section
namespace Graviterra.Probe.Code

open Hat Set Function

variable {S : System} {K : Type} [Field K]
  {ρ : RatFunc K →+* AddMonoid.End (Space S)} {X Y : Set (Space S)}
  (c : Code ρ X) {a b : RatFunc K}

include c

theorem unique (ha : a ≠ 0) (hb : b ≠ 0) (hy : Hat.Single Y)
    (ea : dist (ρ a '' X) Y < 1/2) (eb : dist (ρ b '' X) Y < 1/2) :
    Same a b := by
  by_contra h
  have u := triangle (c.image ha).1 hy (c.image hb).1
  rw [c.separation ha hb h,symmetry Y _] at u
  linarith only [u,ea,eb]

theorem tie (ha : a ≠ 0) : dist (ρ a '' X) {0} = 1/2 :=
  (dist_trivial (c.image ha).1).trans (c.image ha).2

theorem shifted (ha : a ≠ 0) :
    Complements (ρ RatFunc.X '' (ρ a '' X)) (ρ a '' X) := by
  have h : ¬Same (RatFunc.X * a) a := by
    rintro ⟨z,h⟩
    rw [mul_div_cancel_right₀ _ ha] at h
    exact different (K := K) ⟨z,by rw [div_one,h]⟩
  have t := c.apart (mul_ne_zero RatFunc.X_ne_zero ha) ha h
  rw [map_mul] at t
  rw [Set.image_image]
  exact t

theorem old_bound (ha : a ≠ 0) (hy : Hat.Single Y) (h : ρ RatFunc.X '' Y = Y) :
    1/2 ≤ dist (ρ a '' X) Y :=
  away (c.labels RatFunc.X) (invertible ρ RatFunc.X_ne_zero).1
    (c.image ha).1 (c.shifted ha) hy h

theorem probe_bound (hy : Hat.Single Y) (h : ρ RatFunc.X '' Y = Y) : 1/2 ≤ dist X Y := by
  have e := c.old_bound one_ne_zero hy h
  rw [map_one,show (1 : AddMonoid.End (Space S)) '' X = X from image_id _] at e
  exact e

theorem not_fixed : ρ RatFunc.X '' X ≠ X := by
  intro h
  have e := c.probe_bound c.named h
  rw [dist_eq_zero] at e
  norm_num at e

theorem sharp : ∃ Y : Set (Space S), Hat.Single Y ∧ ρ RatFunc.X '' Y = Y ∧
    (∀ a, a ≠ 0 → dist (ρ a '' X) Y = 1/2) ∧
    ∃ a b : RatFunc K, a ≠ 0 ∧ b ≠ 0 ∧ ¬Same a b := by
  refine ⟨{0},trivial S,?_,fun _ => c.tie,RatFunc.X,1,RatFunc.X_ne_zero,one_ne_zero,different⟩
  rw [Set.image_singleton,map_zero]

#print axioms unique
#print axioms tie
#print axioms shifted
#print axioms old_bound
#print axioms probe_bound
#print axioms not_fixed
#print axioms sharp

end Graviterra.Probe.Code
