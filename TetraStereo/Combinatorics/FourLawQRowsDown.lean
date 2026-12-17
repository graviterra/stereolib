import TetraStereo.Combinatorics.FourLawQHalf

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Fold
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {k : ℕ}

def chooseDir (p : ℕ) (g : Half p) := Classical.choose (onto p g)
omit [Fact p.Prime] in
theorem right_inv (g : Half p) : proj p (chooseDir p g) = g :=
  Classical.choose_spec (onto p g)

def down (x : ZMod p → Bool) (g : Half p) (L : Channel p 3) : ℂ :=
  Mirror.row x (chooseDir p g).toMul L.val

theorem down_at (x : ZMod p → Bool) (v : Steps p) (L : Channel p 3) :
    down x (proj p v) L = (Mirror.row x v.toMul L.val : ℂ) := by
  have e := (fibers _ _).mp (right_inv (proj p v))
  unfold down Mirror.row
  rcases e with e|e
  · rw [e]
  rw [e,neg_neg,add_comm]

theorem down_two (x : ZMod p → Bool) (d t : Steps p) (L : Channel p 3) :
    down x (proj p d + proj p t) L =
    light 3 x (d+t) L + light 3 x (d+(t+Select.rev p)) L := by
  rw [← map_add,down_at,Mirror.row,Complex.ofReal_add]
  have e : (d+(t+Select.rev p)).toMul = -(d+t).toMul := by
    change d.toMul*(t.toMul*(-1)) = -(d.toMul*t.toMul)
    rw [mul_neg_one,mul_neg]
  unfold light
  rw [e]
  rfl

theorem down_rat (x : ZMod p → Bool) : Rational (down x) := by
  intro g L
  obtain ⟨d,rfl⟩ := onto p g
  rw [← add_zero (proj p d),← map_zero (proj p),down_two]
  obtain ⟨a,ha⟩ := light_rat 3 x (d+0) L
  obtain ⟨b,hb⟩ := light_rat 3 x (d+(0+Select.rev p)) L
  exact ⟨a+b,by rw [ha,hb];push_cast;rfl⟩

theorem down_probe (x y : ZMod p → Bool) (L : List (Half p × Channel p 3)) :
    Probe (light 3 x) (light 3 y) L.length
      (fun d => shiftedProd (down x) L (proj p d))
      (fun d => shiftedProd (down y) L (proj p d)) := by
  induction L with
  | nil => exact Probe.scalar 1
  | cons t L ih =>
    rcases t with ⟨g,i⟩
    obtain ⟨v,rfl⟩ := onto p g
    simp only [shiftedProd,List.map_cons,List.prod_cons,List.length_cons,down_two]
    rw [Nat.add_comm]
    exact ((Probe.point v i).add (Probe.point (v+Select.rev p) i)).mul ih

theorem down_deck (h : Deck k (light 3 x) (light 3 y)) : Deck k (down x) (down y) := by
  intro L hl
  have e := ((down_probe x y L).raise hl).total h
  have nz : (Fintype.card (Steps p) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ nz
  change _ * ∑ a, shiftedProd (down x) L a = _ * ∑ a, shiftedProd (down y) L a
  rw [← balance _ (onto p),← balance _ (onto p),e]

assert_kernel_only down_deck

end Fold
end Spectral

end Law

end
end TetraStereo.Four
