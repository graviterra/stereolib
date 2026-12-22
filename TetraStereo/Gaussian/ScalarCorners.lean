import TetraStereo.Gaussian.ScalarNormalizer

/-!
# Graviterra — recovering the commutant from involutions

Two opposite square-zero operators whose two products sum to one
provide the four matrix corners. In this situation every element
commuting with all involutions commutes with the entire subring.
Moreover every normalized reduced subring is fixed pointwise.
-/

namespace Graviterra.Normalizer
variable {R : Type*} [Ring R] {E D : Subring R} {u v a : R}

structure Pair (E : Subring R) (u v : R) : Prop where
  up : u ∈ E
  down : v ∈ E
  upzero : u*u = 0
  downzero : v*v = 0
  total : u*v + v*u = 1

variable (p : Pair E u v)
include p

lemma Pair.flip : Pair E v u :=
  ⟨p.down,p.up,p.downzero,p.upzero,(add_comm _ _).trans p.total⟩

lemma Pair.right : u*(u*v) = 0 := by rw [← mul_assoc,p.upzero,zero_mul]

lemma Pair.left : u*v*u = u := by
  have h := congrArg (u * ·) p.total
  dsimp only at h
  rw [mul_add,p.right,zero_add,mul_one,← mul_assoc] at h
  exact h

lemma Pair.cross : Cross E (u*v) u :=
  ⟨E.mul_mem p.up p.down,p.up,by rw [← mul_assoc,p.left],p.left,p.right⟩

lemma Pair.inject {z : R} (hz : z ∈ E) (he : z*(u*v) = 0) {t : R} (ht : t ∈ E) :
    Cross E (u*v) (u*v*t*z) where
  diag := p.cross.diag
  elem := E.mul_mem (E.mul_mem p.cross.diag ht) hz
  proj := p.cross.proj
  out := by rw [← mul_assoc,← mul_assoc,p.cross.proj]
  back := by rw [mul_assoc,he,mul_zero]

def CommutesAcross (E : Subring R) (a : R) := ∀ {e n : R}, Cross E e n → Commute a n

theorem Pair.row (c : CommutesAcross E a) {t : R} (ht : t ∈ E) :
    Commute a (u*v*t) := by
  have h₁ := (c (p.inject p.up p.right ht)).mul_right (c p.flip.cross)
  have h₂ := c (p.inject p.flip.cross.diag (show v*u*(u*v) = 0 by
    rw [mul_assoc,p.right,mul_zero]) ht)
  have h := h₁.add_right h₂
  rw [mul_assoc (u*v*t),← mul_add,p.total,mul_one] at h
  exact h

theorem Pair.all (c : CommutesAcross E a) {t : R} (ht : t ∈ E) :
    Commute a t := by
  have h := (p.row c ht).add_right (p.flip.row c ht)
  rw [← add_mul,p.total,one_mul] at h
  exact h

theorem Pair.central_iff :
    (∀ g ∈ E, g*g = 1 → Commute a g) ↔ ∀ t ∈ E, Commute a t := by
  refine ⟨fun h _ ht => p.all (fun {_ _} n => n.central h) ht,fun h g hg _ => h g hg⟩

theorem Pair.normal_iff (t : NoTwo R) (d : Reduced D) :
    Stable E D ↔ ∀ a ∈ D, ∀ z ∈ E, Commute a z := by
  constructor
  · intro h a ha z hz
    exact p.all (fun {_ _} n => n.commutes t d h ha) hz
  intro h g hg e x hx
  rw [← (h _ hx _ hg).eq,mul_assoc,e,mul_one]
  exact hx

#print axioms Pair.all
#print axioms Pair.central_iff
#print axioms Pair.normal_iff

end Graviterra.Normalizer
