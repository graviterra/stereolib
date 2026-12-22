import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Graviterra — rank tradeoff for a recovered adjoint

In DUALITY.md the exterior annihilator gives the adjoint on arithmetic
graphs. We prove the defect inequality for every self-adjoint comparator,
the two-corner identity and its exact cost, and the feasible region
given closure under the indicated mixtures. Construction of the diagram
actions and the total-score event projections is separate.
-/

noncomputable section
namespace Graviterra.ScalarAdjoint

variable {A : Type*} [Ring A] [StarRing A]

structure Ranked (A : Type*) [Ring A] [StarRing A] where
  rk : A → ℝ
  adj : ∀ x, rk (star x) = rk x
  tri : ∀ x y, rk (x + y) ≤ rk x + rk y
  neg : ∀ x, rk (-x) = rk x
  right : ∀ a u, IsUnit u → rk (a * u) = rk a

variable (R : Ranked A)

/-- The image of the marked adjoint is y, while the adjoint of the image
is star x. Their discrepancy is measured without assuming they agree. -/
theorem bound (x y c : A) (hc : star c = c) :
    R.rk (x - y) ≤ 2 * R.rk (x - c) + R.rk (star x - y) := by
  have he : R.rk (c - star x) = R.rk (x - c) := by
    rw [← neg_sub, R.neg, ← R.adj (x - c), star_sub, hc]
  have h₁ := R.tri (x - c) (c - star x)
  have h₂ := R.tri (x - star x) (star x - y)
  rw [sub_add_sub_cancel, he] at h₁
  rw [sub_add_sub_cancel] at h₂
  linarith only [h₁, h₂]

theorem half (x c : A) (hc : star c = c) (sep : R.rk (x - star x) = 1) :
    1 / 2 ≤ R.rk (x - c) := by
  have he : R.rk (c - star x) = R.rk (x - c) := by
    rw [← neg_sub, R.neg, ← R.adj (x - c), star_sub, hc]
  have h := R.tri (x - c) (c - star x)
  rw [sub_add_sub_cancel, he, sep] at h
  linarith only [h]

def patch (z x y : A) : A := z * x + (1 - z) * y

theorem patch_adjoint (z x y : A) (hz : star z = 1 - z)
    (hx : Commute (star x) z) (hy : Commute (star y) z) :
    star (patch z x y) = patch z (star y) (star x) := by
  unfold patch
  rw [star_add, star_mul, star_mul, star_sub, star_one, hz, sub_sub_cancel,
    mul_sub, mul_one, hx.eq, hy.eq, sub_mul, one_mul, add_comm]

/-- Dualizing the second corner yields a pointwise self-adjoint copy. -/
theorem self_adjoint (z x : A) (hz : star z = 1 - z)
    (hx : Commute (star x) z) (hy : Commute x z) :
    star (patch z x (star x)) = patch z x (star x) := by
  rw [patch_adjoint z x _ hz hx (by simpa only [star_star] using hy), star_star]

omit [StarRing A] in
theorem patch_mul (z x y a b : A) (hz : z * z = z)
    (hx : Commute x z) (hy : Commute y z) :
    patch z x y * patch z a b = patch z (x * a) (y * b) := by
  have h₁ : patch z x y * z = z * x := by
    rw [patch, add_mul, mul_assoc, mul_assoc, hx.eq, hy.eq,
      ← mul_assoc, ← mul_assoc, hz, sub_mul, one_mul, hz, sub_self, zero_mul, add_zero]
  have h₂ : patch z x y * (1 - z) = (1 - z) * y := by
    rw [mul_sub, mul_one, h₁, patch, add_sub_cancel_left]
  change patch z x y * (z * a + (1 - z) * b) = _
  rw [mul_add, ← mul_assoc, ← mul_assoc, h₁, h₂, mul_assoc, mul_assoc, patch]

theorem patch_unitary (z x y : A) (hz : star z = 1 - z) (hid : z * z = z)
    (hc : star x = x) (hd : star y = y) (hx : Commute x z) (hy : Commute y z)
    (hxy : x * y = 1) (hyx : y * x = 1) :
    patch z x y * star (patch z x y) = 1 ∧ star (patch z x y) * patch z x y = 1 := by
  rw [patch_adjoint z x y hz (hc.symm ▸ hx) (hd.symm ▸ hy), hc, hd,
    patch_mul z x y y x hid hx hy, patch_mul z y x x y hid hy hx, hxy, hyx,
    patch, mul_one, mul_one, add_sub_cancel]
  exact ⟨rfl,rfl⟩

theorem patch_distance (z x y : A) (h : IsUnit (y - x)) :
    R.rk (patch z x y - x) = R.rk (1 - z) := by
  have he : patch z x y - x = (1 - z) * (y - x) := by
    rw [patch, mul_sub, sub_mul (1 : A) z x, one_mul, sub_sub_eq_add_sub, add_comm]
  rw [he, R.right _ _ h]

/-- On pieces of weights p, q, r, s use the four vertices
(0,1), (1/2,0), (1,0), (1,1). -/
def Mixture (e d : ℝ) : Prop :=
  ∃ p q r s : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧
    p+q+r+s = 1 ∧ e = q/2 + r + s ∧ d = p+s

theorem region (e d : ℝ) :
    Mixture e d ↔ 0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ d ∧ d ≤ 1 ∧ 1 ≤ 2*e+d := by
  constructor
  · rintro ⟨p,q,r,s,hp,hq,hr,hs,ht,he,hd⟩
    constructor
    · linarith
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨_, he, hd, hd', hb⟩
    by_cases h : e + d ≤ 1
    · exact ⟨d, 2*(1-e-d), 2*e+d-1, 0, hd, by linarith, by linarith, le_rfl,
        by linarith, by linarith, by linarith⟩
    · exact ⟨1-e, 0, 1-d, e+d-1, by linarith, le_rfl, by linarith, by linarith,
        by linarith, by linarith, by linarith⟩

#print axioms bound
#print axioms half
#print axioms self_adjoint
#print axioms patch_unitary
#print axioms patch_distance
#print axioms region

end Graviterra.ScalarAdjoint
end
