import TetraStereo.Gaussian.ScalarAdjoint
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Equiv

/-!
# Graviterra — two substitutions and the adjoint pair

DUALITY §3 and ADJOINT-PAIR §3 use the same product algebra. Its two
coordinates are represented by the field and its adjoint on complementary
projections. The fields need not commute before compression.
-/

noncomputable section
namespace Graviterra.Dual

open ScalarAdjoint

variable {F A : Type*} [Field F] [Ring A] [StarRing A]

structure Corner (f : F →+* A) (z : A) : Prop where
  idem : z * z = z
  adj : star z = 1 - z
  comm : ∀ x, Commute (f x) z

namespace Corner

variable {f : F →+* A} {z : A}

theorem adj_comm (Q : Corner f z) (x : F) : Commute (star (f x)) z := by
  rw [commute_star_comm, Q.adj]
  exact (Commute.one_right _).sub_right (Q.comm x)

/-- The product field algebra with coordinate exchange as adjoint. -/
def embed (Q : Corner f z) : F × F →+* A where
  toFun p := patch z (f p.1) (star (f p.2))
  map_zero' := by simp [patch]
  map_one' := by simp [patch]
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, star_add, patch,
      mul_add, add_add_add_comm]
  map_mul' p q := by
    change patch z (f (p.1*q.1)) (star (f (p.2*q.2))) =
      patch z (f p.1) (star (f p.2)) * patch z (f q.1) (star (f q.2))
    rw [patch_mul z _ _ _ _ Q.idem (Q.comm _) (Q.adj_comm _),
      mul_comm p.2 q.2, map_mul, map_mul, star_mul]

theorem embed_adj (Q : Corner f z) (x y : F) :
    star (Q.embed (x,y)) = Q.embed (y,x) := by
  change star (patch z (f x) (star (f y))) = patch z (f y) (star (f x))
  rw [patch_adjoint z _ _ Q.adj (Q.adj_comm _) (by rw [star_star]; exact Q.comm _),
    star_star]

theorem embed_left (Q : Corner f z) (x y : F) :
    z * Q.embed (x,y) = z * f x := by
  change z * (z * f x + (1-z) * star (f y)) = _
  rw [mul_add, ← mul_assoc, Q.idem, ← mul_assoc, mul_sub, mul_one, Q.idem,
    sub_self, zero_mul, add_zero]

theorem embed_injective (Q : Corner f z) (hz : z ≠ 0) : Function.Injective Q.embed := by
  have first : ∀ x y u v, Q.embed (x,y) = Q.embed (u,v) → x = u := by
    intro x y u v h
    have he : z * f (x-u) = 0 := by
      rw [map_sub, mul_sub, ← Q.embed_left x y, h, Q.embed_left, sub_self]
    by_contra hn
    apply hz
    calc
      z = z * f (x-u) * f ((x-u)⁻¹) := by
        rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hn), map_one, mul_one]
      _ = 0 := by rw [he, zero_mul]
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  refine Prod.ext (first x y u v h) (first y x v u ?_)
  rw [← Q.embed_adj x y, ← Q.embed_adj u v, h]

theorem recover (Q : Corner f z) {x y : F} (h : star (f y) = f x) :
    Q.embed (x,y) = f x := by
  change z * f x + (1-z) * star (f y) = _
  rw [h, ← add_mul, add_sub_cancel, one_mul]

/-- A field automorphism acts by the same rule in both product coordinates.
In operator coordinates the second rule is conjugated by the adjoint. -/
theorem action (Q : Corner f z) (g : F ≃+* F) (hg : Function.Involutive g) :
    Function.Involutive (RingEquiv.prodCongr g g) ∧
    ∀ p : F × F, star (Q.embed ((RingEquiv.prodCongr g g) p)) =
      Q.embed ((RingEquiv.prodCongr g g) p.swap) := by
  constructor
  · rintro ⟨x,y⟩
    exact Prod.ext (hg x) (hg y)
  · rintro ⟨x,y⟩
    exact Q.embed_adj (g x) (g y)

/-- The two simultaneous substitutions and identification of the
original operators in the product. -/
theorem substitutions (Q : Corner f z) (g : F ≃+* F) (u c : F)
    (hu : star (f u) = f (u⁻¹)) (hc : star (f c) = f c)
    (hci : star (f (c⁻¹)) = f (c⁻¹)) (huc : g u = c) (hcu : g c = u) :
    Q.embed (u,u⁻¹) = f u ∧ Q.embed (c,c) = f c ∧
    Q.embed ((RingEquiv.prodCongr g g) (u,u⁻¹)) = patch z (f c) (f (c⁻¹)) ∧
    Q.embed ((RingEquiv.prodCongr g g) (c,c)) = patch z (f u) (f (u⁻¹)) := by
  refine ⟨Q.recover (by rw [← hu, star_star]), Q.recover hc, ?_, ?_⟩
  · change patch z (f (g u)) (star (f (g (u⁻¹)))) = _
    rw [map_inv₀, huc, hci]
  · change patch z (f (g c)) (star (f (g c))) = _
    rw [hcu, hu]

/-- Realize a hidden field with prescribed values where the chosen
automorphism already agrees with the adjoint. -/
def hidden (Q : Corner f z) (α : F ≃+* F) : F →+* A :=
  Q.embed.comp ((RingHom.id F).prod α.toRingHom)

theorem prescribed (Q : Corner f z) (α : F ≃+* F) (x : F)
    (hx : f (α x) = star (f x)) : Q.hidden α x = f x :=
  Q.recover (x := x) (y := α x) (by rw [hx, star_star])

theorem commute_hidden (Q : Corner f z) (α : F ≃+* F) (x y : F) :
    Commute (Q.hidden α x) (star (Q.hidden α y)) := by
  change Q.embed (x,α x) * star (Q.embed (y,α y)) =
    star (Q.embed (y,α y)) * Q.embed (x,α x)
  rw [Q.embed_adj, ← map_mul, ← map_mul, mul_comm]

/-- Direct extraction of the first projection. A single point moved
by the square of the extending automorphism suffices. -/
theorem extract (Q : Corner f z) (α : F ≃+* F) (a : F) (ha : a ≠ α (α a)) :
    (Q.hidden α a - star (Q.hidden α (α a))) * Q.hidden α ((a - α (α a))⁻¹) = z := by
  let d := a - α (α a)
  have hd : d ≠ 0 := sub_ne_zero.mpr ha
  change (Q.embed (a, α a) - star (Q.embed (α a, α (α a)))) *
    Q.embed (d⁻¹, α (d⁻¹)) = z
  have he : ((a,α a) - (α (α a),α a)) * (d⁻¹,α (d⁻¹)) = ((1,0) : F × F) :=
    Prod.ext (mul_inv_cancel₀ hd) (by change (α a - α a) * _ = 0; rw [sub_self, zero_mul])
  rw [Q.embed_adj, ← map_sub, ← map_mul, he]
  change z * f 1 + (1-z) * star (f 0) = z
  simp

end Corner

#print axioms Corner.embed_injective
#print axioms Corner.action
#print axioms Corner.substitutions
#print axioms Corner.prescribed
#print axioms Corner.commute_hidden
#print axioms Corner.extract

end Graviterra.Dual
end
