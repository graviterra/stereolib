import TetraStereo.Gaussian.DualFixed
import TetraStereo.Gaussian.DualCorners
import Mathlib.Tactic.NoncommRing

/-!
# Graviterra — simultaneous sharp errors with one projection

For the entire lower boundary in DUALITY §§5–6 use inversion on a
projection q and direct substitution everywhere else. The defect then
lives exactly on the complement of q and its adjoint. We prove both
rank identities from operator identities and prove optimality against
every self-adjoint comparator. The existence of the Gaussian projection
with a prescribed mass is separate.
-/

noncomputable section
namespace Graviterra.Dual

open ScalarAdjoint
open scoped IntermediateField

variable {B F A : Type*} [Field B] [Field F] [Algebra B F] [Ring A] [StarRing A]
  {R : Ranked A} {f : F →+* A} {q : A}

/-- The additional normalized rank laws needed for equality. -/
structure Normal (R : Ranked A) : Prop where
  zero : R.rk 0 = 0
  one : R.rk 1 = 1
  add : ∀ x y, x*x = x → y*y = y → x*y = 0 → y*x = 0 →
    R.rk (x+y) = R.rk x + R.rk y

omit [StarRing A] in
theorem compl_idem (x : A) (hx : x*x = x) : (1-x)*(1-x) = 1-x := by
  rw [sub_mul, one_mul, mul_sub, mul_one, hx, sub_self, sub_zero]

theorem Normal.compl (N : Normal R) (x : A) (hx : x*x = x) :
    R.rk (1-x) = 1 - R.rk x := by
  have h := N.add x (1-x) hx (compl_idem x hx)
    (by rw [mul_sub, mul_one, hx, sub_self])
    (by rw [sub_mul, one_mul, hx, sub_self])
  rw [add_sub_cancel, N.one] at h
  linarith

theorem Normal.half (N : Normal R) (P : Corner f q) : R.rk q = 1/2 := by
  have h := R.adj q
  rw [P.adj, N.compl _ P.idem] at h
  linarith

theorem Normal.separated (N : Normal R) (g : F →+* A) {x y : F} (hne : x ≠ y) :
    R.rk (g x - g y) = 1 := by
  have hu := ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map g)
  have h := R.right 1 _ hu
  rw [one_mul, map_sub, N.one] at h
  exact h

/-- On the chosen projection q use the inverse-variable substitution.
No requirement is made that q and its adjoint exhaust the identity. -/
structure Pieces (f : F →+* A) (q : A) : Prop where
  idem : q*q = q
  left : q * star q = 0
  right : star q * q = 0
  comm : ∀ x, Commute (f x) q
  real : ∀ x, star (f x) = f x

namespace Pieces

/-- The original corner is the zero-defect case. -/
theorem of_corner (P : Corner f q) (hf : ∀ x, star (f x) = f x) : Pieces f q :=
  ⟨P.idem, by rw [P.adj, mul_sub, mul_one, P.idem, sub_self],
    by rw [P.adj, sub_mul, one_mul, P.idem, sub_self], P.comm, hf⟩

def mixed (P : Pieces f q) (σ : F ≃ₐ[B] F) : F →+* A where
  toFun x := patch (1-q) (f x) (f (σ x))
  map_zero' := by simp [patch]
  map_one' := by simp [patch]
  map_add' x y := by simp only [map_add, patch, mul_add, add_add_add_comm]
  map_mul' x y := by
    change patch (1-q) (f (x*y)) (f (σ (x*y))) =
      patch (1-q) (f x) (f (σ x)) * patch (1-q) (f y) (f (σ y))
    rw [patch_mul _ _ _ _ _ (compl_idem q P.idem)
      ((Commute.one_right _).sub_right (P.comm _))
      ((Commute.one_right _).sub_right (P.comm _)), map_mul, map_mul, map_mul]

theorem formula (P : Pieces f q) (σ : F ≃ₐ[B] F) (x : F) :
    P.mixed σ x = (1-q) * f x + q * f (σ x) := by
  change patch (1-q) (f x) (f (σ x)) = _
  rw [patch, sub_sub_cancel]

theorem defect (P : Pieces f q) (σ : F ≃ₐ[B] F) {x : F} (hx : σ (σ x) = x) :
    star (P.mixed σ x) - P.mixed σ (σ x) =
      (1-(q+star q)) * (f x - f (σ x)) := by
  have comm (a : F) : Commute (f a) (star q) := by
    rw [← commute_star_comm, P.real]; exact P.comm a
  rw [P.formula, P.formula, star_add, star_mul, star_mul, star_sub, star_one,
    P.real, P.real, hx, mul_sub, mul_one, (comm x).eq, (comm (σ x)).eq]
  noncomm_ring

theorem bad_mass (P : Pieces f q) (N : Normal R) :
    R.rk (1-(q+star q)) = 1 - 2*R.rk q := by
  have hs : star q * star q = star q := by rw [← star_mul, P.idem]
  have h : (q+star q)*(q+star q) = q+star q := by
    rw [add_mul, mul_add, mul_add, P.idem, hs, P.left, P.right, add_zero, zero_add]
  rw [N.compl _ h, N.add _ _ P.idem hs P.left P.right, R.adj, two_mul]

theorem moved (P : Pieces f q) (N : Normal R) (σ : F ≃ₐ[B] F) {x : F}
    (hx : σ (σ x) = x) (hm : σ x ≠ x) :
    R.rk (P.mixed σ x - f x) = R.rk q ∧
    R.rk (star (P.mixed σ x) - P.mixed σ (σ x)) = 1 - 2*R.rk q := by
  have hu : IsUnit (f (σ x) - f x) := by
    rw [← map_sub]; exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hm)).map f
  have hv : IsUnit (f x - f (σ x)) := by
    rw [← map_sub]; exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hm.symm)).map f
  constructor
  · change R.rk (patch (1-q) (f x) (f (σ x)) - f x) = _
    rw [patch_distance _ _ _ _ hu, sub_sub_cancel]
  · rw [P.defect σ hx, R.right _ _ hv, P.bad_mass N]

theorem stationary (P : Pieces f q) (σ : F ≃ₐ[B] F) {x : F} (hx : σ x = x) :
    P.mixed σ x = f x ∧ star (P.mixed σ x) = P.mixed σ (σ x) := by
  have he : P.mixed σ x = f x := by
    rw [P.formula, hx, ← add_mul, sub_add_cancel, one_mul]
  exact ⟨he, by rw [hx, he, P.real]⟩

/-- A single field homomorphism gives the error and defect on the whole
simple extension. The defect of each challenger g is measured only on x. -/
theorem simultaneous (P : Pieces f q) (N : Normal R)
    (σ : F ≃ₐ[B] F) (t : F) (ht : σ t = t⁻¹) (hm : t ≠ t⁻¹) (ε : ℝ)
    (hq : R.rk q = (1-ε)/2) :
    ∀ x ∈ B⟮t⟯,
      (x ∈ B⟮t+t⁻¹⟯ → P.mixed σ x = f x ∧ star (P.mixed σ x) = P.mixed σ (σ x)) ∧
      (x ∉ B⟮t+t⁻¹⟯ → R.rk (P.mixed σ x - f x) = (1-ε)/2 ∧
        R.rk (star (P.mixed σ x) - P.mixed σ (σ x)) = ε) ∧
      ∀ (g : F →+* A) (c : A), star c = c →
        R.rk (star (g x) - g (σ x)) ≤ ε →
        R.rk (P.mixed σ x - f x) ≤ R.rk (g x - c) := by
  intro x hx
  have hiff := fixed_iff σ t ht hm hx
  refine ⟨fun h => P.stationary σ (hiff.mpr h), ?_, ?_⟩
  · intro h
    obtain ⟨he,hd⟩ := P.moved N σ (inversion_twice σ t ht hx) (mt hiff.mp h)
    exact ⟨he.trans hq, by linarith only [hq,hd]⟩
  · intro g c hc hd
    by_cases h : σ x = x
    · rw [(P.stationary σ h).1, sub_self, N.zero]
      have hpos := R.tri (g x - c) (-(g x - c))
      rw [add_neg_cancel, N.zero, R.neg] at hpos
      linarith only [hpos]
    · rw [(P.moved N σ (inversion_twice σ t ht hx) h).1, hq]
      have hb := bound R (g x) (g (σ x)) c hc
      rw [N.separated g (Ne.symm h)] at hb
      linarith only [hb,hd]

end Pieces

#print axioms Normal.half
#print axioms Pieces.defect
#print axioms Pieces.bad_mass
#print axioms Pieces.moved
#print axioms Pieces.simultaneous

end Graviterra.Dual
end
