import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Graviterra — simultaneous reduction of truncated pencils

A central nilpotent variable n commutes with a possibly noncommutative
coefficient ring. Every constant pivot admits an inner inverse. Elimination
below is entirely in the ring. It works for all rank functions at once and
does not require that the ambient ring itself be regular.
-/

noncomputable section
namespace Graviterra.Primary
variable {R : Type*} [Ring R]

/-- Additivity on independent input and output corners, and invariance
under invertible changes of variables. The values may be signed. -/
structure RankRule (R : Type*) [Ring R] where
  val : R → ℝ
  zero : val 0 = 0
  left : ∀ u x, IsUnit u → val (u * x) = val x
  right : ∀ x u, IsUnit u → val (x * u) = val x
  split : ∀ x y e f, e*x = x → e*y = 0 → x*f = x → y*f = 0 →
    val (x+y) = val x + val y

/-- In the truncated polynomial algebra this is extraction of the
constant term, with a generalized inverse for that coefficient. -/
structure Thickening (R : Type*) [Ring R] where
  n : R
  constant : Set R
  central : ∀ x, Commute n x
  reduce : ∀ x, ∃ a ∈ constant, ∃ y, x = a + n*y
  regular : ∀ a ∈ constant, ∃ b, a*b*a = a

namespace Thickening
variable (C : Thickening R)

theorem reflexive {a : R} (h : a ∈ C.constant) :
    ∃ b, a*b*a = a ∧ b*a*b = b := by
  obtain ⟨c, hc⟩ := C.regular a h
  refine ⟨c*a*c, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, hc, hc]
  · calc
      _ = c * (a*c*a) * c*a*c := by noncomm_ring
      _ = c * (a*c*a) * c := by
        conv_lhs => rw [hc]
        noncomm_ring
      _ = _ := by rw [hc]

/-- One exact pivot. The residual factor works simultaneously for all
rank rules and for every preceding power of the nilpotent element. -/
theorem pivot (hn : IsNilpotent C.n) (x : R) :
    ∃ a ∈ C.constant, ∃ y, ∀ (r : RankRule R) (k : ℕ),
      r.val (C.n^k*x) = r.val (C.n^k*a) + r.val (C.n^(k+1)*y) := by
  obtain ⟨a, ha, z, hx⟩ := C.reduce x
  obtain ⟨b, hab, hba⟩ := C.reflexive ha
  have hu : IsUnit (1 + b * (C.n*z)) := by
    rw [← mul_assoc, ← (C.central b).eq, mul_assoc]
    exact ((C.central (b*z)).isNilpotent_mul_right hn).isUnit_one_add
  let v : R := ↑hu.unit⁻¹
  have hv : IsUnit v := hu.unit⁻¹.isUnit
  have hi : (1 + b * (C.n*z)) * v = 1 := hu.mul_val_inv
  let t := (1 - a*b) * (C.n*z) * v
  have ht : x*v = a + t := by
    calc
      x*v = (a * (1 + b * (C.n*z)) + (1 - a*b) * (C.n*z)) * v := by
        rw [hx]
        noncomm_ring
      _ = _ := by rw [add_mul, mul_assoc, hi, mul_one]
  have hb : b*t = 0 := by
    have h : b * (1 - a*b) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hba, sub_self]
    unfold t
    rw [← mul_assoc, ← mul_assoc, h, zero_mul, zero_mul]
  have hw : IsUnit (1 - t*b) := by
    apply IsNilpotent.isUnit_one_sub
    refine ⟨2, ?_⟩
    rw [pow_two, ← mul_assoc, mul_assoc t b t, hb, mul_zero, zero_mul]
  let y := (1 - a*b) * z * v * (1 - b*a)
  have hy : C.n*y = t*(1 - b*a) := by
    unfold y t
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, (C.central (1-a*b)).eq, mul_assoc (1-a*b)]
  have he : (1-t*b)*(x*v) = a + C.n*y := by
    rw [ht, hy, sub_mul, one_mul, mul_add (t*b), mul_assoc t b t, hb, mul_zero]
    noncomm_ring
  have h₁ : (a*b)*(C.n*y) = 0 := by
    rw [hy, ← mul_assoc, mul_assoc a b t, hb, mul_zero, zero_mul]
  have h₂ : (C.n*y)*(b*a) = 0 := by
    have h : (1-b*a)*b = 0 := by rw [sub_mul, one_mul, hba, sub_self]
    rw [hy, ← mul_assoc, mul_assoc t (1-b*a) b, h, mul_zero, zero_mul]
  refine ⟨a, ha, y, fun r k => ?_⟩
  have central (z : R) : C.n^k*z = z*C.n^k := ((C.central z).pow_left k).eq
  calc
    r.val (C.n^k*x) = r.val ((1-t*b)*((C.n^k*x)*v)) := by
      rw [r.left _ _ hw, r.right _ _ hv]
    _ = r.val (C.n^k*a + C.n^k*(C.n*y)) := by
      rw [mul_assoc (C.n^k) x v, ← mul_assoc (1-t*b), ← central, mul_assoc,
        he, mul_add]
    _ = _ := by
      rw [pow_succ, mul_assoc (C.n^k) C.n y]
      apply r.split _ _ (a*b) (b*a)
      · rw [← mul_assoc, ← central, mul_assoc, hab]
      · rw [← mul_assoc, ← central, mul_assoc, h₁, mul_zero]
      · rw [mul_assoc, ← mul_assoc a b a, hab]
      · rw [mul_assoc, h₂, mul_zero]

theorem agree_at (r s : RankRule R) (h : ℕ) (hn : C.n^h = 0)
    (base : ∀ k < h, ∀ a ∈ C.constant, r.val (C.n^k*a) = s.val (C.n^k*a))
    (m k : ℕ) (hk : k + m = h) (x : R) : r.val (C.n^k*x) = s.val (C.n^k*x) := by
  induction m generalizing k x with
  | zero =>
    rw [Nat.add_zero] at hk
    rw [hk, hn, zero_mul, r.zero, s.zero]
  | succ m ih =>
    obtain ⟨a, ha, y, eq⟩ := C.pivot ⟨h, hn⟩ x
    rw [eq r k, eq s k, base k (by omega) a ha, ih (k+1) (by omega) y]

/-- Testing the scalar powers on constant coefficients suffices for
every element, including arbitrary matrices in a matrix thickening. -/
theorem agree (r s : RankRule R) (h : ℕ) (hn : C.n^h = 0)
    (base : ∀ k < h, ∀ a ∈ C.constant, r.val (C.n^k*a) = s.val (C.n^k*a)) :
    r.val = s.val := by
  funext x
  simpa only [pow_zero, one_mul] using C.agree_at r s h hn base h 0 (zero_add h) x

end Thickening
end Graviterra.Primary

#print axioms Graviterra.Primary.Thickening.pivot
#print axioms Graviterra.Primary.Thickening.agree
