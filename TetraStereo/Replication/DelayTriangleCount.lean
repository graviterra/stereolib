import TetraStereo.Replication.DelayTriangleActive
import Mathlib.Algebra.BigOperators.Fin

/-!
# The weighted triangle lower bound

A cyclic choice in the certificate would give a strict cycle of
inequalities. At a sink the incoming edges together pay the lighter
of their weights times all the charges on the remaining edge.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

/-- Vertex, edge and cheapest two-step path contributions, with consecutive
edge weights x, y, z around the triangle. -/
def triangleCost (x y z : ℕ) := 3+x+y+z+min (x*y) (min (y*z) (z*x))

namespace DelayTriangle

private def Edge (x a b f c : ℕ) : Prop :=
  0 < x → (f < b ∧ x+x*f ≤ a+b) ∨ (c < a ∧ x+x*c ≤ a+b)

private theorem lower {x a b f c : ℕ} (h : Edge x a b f c) : x ≤ a+b := by
  by_cases hx : 0 < x
  · rcases h hx with h|h <;> omega
  · omega

private theorem sink {m x y z u v i j : ℕ}
    (hi : x+x*u ≤ i) (hj : y+y*v ≤ j) (hz : z ≤ u+v)
    (hm : m ≤ z*x) (hn : m ≤ z*y) : x+y+z+m ≤ i+j+(u+v) := by
  have p : m ≤ x*u+y*v := by
    rcases le_total x y with h|h
    · have a := Nat.mul_le_mul_right x hz
      rw [Nat.add_mul,Nat.mul_comm u,Nat.mul_comm v] at a
      have b := Nat.mul_le_mul_right v h
      omega
    · have a := Nat.mul_le_mul_right y hz
      rw [Nat.add_mul,Nat.mul_comm u,Nat.mul_comm v] at a
      have b := Nat.mul_le_mul_right u h
      omega
  omega

private theorem count {x y z a b c d e f : ℕ}
    (h : Edge x a b f c) (k : Edge y c d b e) (l : Edge z e f d a) :
    triangleCost x y z ≤ 3+(a+b)+(c+d)+(e+f) := by
  have u := lower h
  have v := lower k
  have w := lower l
  let m := min (x*y) (min (y*z) (z*x))
  have xy : m ≤ x*y := min_le_left _ _
  have yz : m ≤ y*z := (min_le_right _ _).trans (min_le_left _ _)
  have zx : m ≤ z*x := (min_le_right _ _).trans (min_le_right _ _)
  change 3+x+y+z+m ≤ _
  by_cases hx : x = 0
  · rw [hx,zero_mul] at xy; omega
  by_cases hy : y = 0
  · rw [hy,zero_mul] at yz; omega
  by_cases hz : z = 0
  · rw [hz,zero_mul] at zx; omega
  have one (h1 : x+x*f ≤ a+b) (h2 : y+y*e ≤ c+d) :
      x+y+z+m ≤ a+b+(c+d)+(f+e) :=
    sink h1 h2 (by omega) zx (by rwa [Nat.mul_comm z])
  have two (h1 : y+y*b ≤ c+d) (h2 : z+z*a ≤ e+f) :
      y+z+x+m ≤ c+d+(e+f)+(b+a) :=
    sink h1 h2 (by omega) xy (by rwa [Nat.mul_comm x])
  have three (h1 : z+z*d ≤ e+f) (h2 : x+x*c ≤ a+b) :
      z+x+y+m ≤ e+f+(a+b)+(d+c) :=
    sink h1 h2 (by omega) yz (by rwa [Nat.mul_comm y])
  rcases h (by omega) with ⟨r,h1⟩|⟨r,h1⟩
  · rcases k (by omega) with ⟨s,h2⟩|⟨s,h2⟩
    · rcases l (by omega) with ⟨t,h3⟩|⟨t,h3⟩
      · omega
      · have := two h2 h3; omega
    · have := one h1 h2; omega
  · rcases l (by omega) with ⟨t,h3⟩|⟨t,h3⟩
    · have := three h3 h1; omega
    · rcases k (by omega) with ⟨s,h2⟩|⟨s,h2⟩
      · have := two h2 h3; omega
      · omega

private theorem simplify {a b f c x : ℕ}
    (h : 0 < x →
      (1+(a+f) ≤ a+b ∧ x*(1+(a+f)) ≤ (x+1)*a+b) ∨
      (1+(b+c) ≤ b+a ∧ x*(1+(b+c)) ≤ (x+1)*b+a)) :
    Edge x a b f c := by
  intro hx
  have t := h hx
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at t
  omega

end DelayTriangle
open DelayTriangle

/-- Weighted triangle lower bound for distinct positions. -/
theorem triangle_slots {W : Type*} [Fintype W] (q : Fin 3 → Fin 3 → ℕ)
    (diag : ∀ i, q i i = 0) (symm : ∀ i j, q i j = q j i)
    (g : Fin 3 → W → ℝ)
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k) (win : ∀ i, 0 < ∑ w, g i w)
    (block : ∀ i k, i ≠ k → ∀ s : Finset W, s.card ≤ q i k + 1 →
      (∑ w ∈ s, g i w) ≤ 0 ∨ (∑ w ∈ s, g k w) ≤ 0) :
    triangleCost (q 0 1) (q 1 2) (q 2 0) ≤ Fintype.card W := by
  obtain ⟨c,hc,b,h⟩ := activation q diag symm g single win block
  have one := h 0 1
  have two := h 1 2
  have three := h 2 0
  simp only [Fin.sum_univ_three,hc,zero_add,add_zero] at one two three b
  rw [Nat.add_comm (c 1 0) (c 1 2)] at two
  rw [Nat.add_comm (c 2 0) (c 2 1)] at two
  rw [Nat.add_comm (c 0 1) (c 0 2)] at three
  have t := DelayTriangle.count (simplify one) (simplify two) (simplify three)
  omega

#print axioms triangle_slots
end Replication.GraphMargin
