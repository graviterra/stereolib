import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For a centre translated to zero, recover the allowable fourth ray from an
ordered basis of three retained rays. Strict containment means four strictly
positive barycentric weights summing to one with weighted position zero. -/
namespace TetrahedralCoreCone

abbrev R3 := Fin 3 → ℝ

/-- Conditions in the three retained-ray coordinates, including normalization. -/
def Weights (x y z a b c d : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a + b + c + d = 1 ∧
    a + d*x = 0 ∧ b + d*y = 0 ∧ c + d*z = 0

/-- All negative fourth-ray coordinates supply an explicit normalized witness. -/
theorem negative_witness {x y z : ℝ} (hx : x < 0) (hy : y < 0) (hz : z < 0) :
    let s := 1-x-y-z
    Weights x y z (-x/s) (-y/s) (-z/s) (1/s) := by
  dsimp [Weights]
  have hs : 0 < 1-x-y-z := by linarith
  refine ⟨div_pos (neg_pos.mpr hx) hs, div_pos (neg_pos.mpr hy) hs,
    div_pos (neg_pos.mpr hz) hs, div_pos zero_lt_one hs, ?_, ?_, ?_, ?_⟩ <;>
    field_simp [ne_of_gt hs] <;> ring

private theorem negative_coord {a d x : ℝ} (ha : 0 < a) (hd : 0 < d)
    (h : a+d*x = 0) : x < 0 := by
  by_contra! hx
  linarith [mul_nonneg hd.le hx]

theorem strict_iff_negative (x y z : ℝ) :
    (∃ a b c d, Weights x y z a b c d) ↔ x < 0 ∧ y < 0 ∧ z < 0 := by
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, _, h₁, h₂, h₃⟩
    exact ⟨negative_coord ha hd h₁, negative_coord hb hd h₂, negative_coord hc hd h₃⟩
  · rintro ⟨hx, hy, hz⟩
    exact ⟨_, _, _, _, negative_witness hx hy hz⟩

def StrictOrigin {V : Type*} [AddCommGroup V] [Module ℝ V] (u v w p : V) : Prop :=
  ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a+b+c+d = 1 ∧
    a • u + b • v + c • w + d • p = 0

private theorem vector_iff (x y z a b c d : ℝ) :
    a • (![1,0,0] : R3) + b • ![0,1,0] + c • ![0,0,1] + d • ![x,y,z] = 0 ↔
      a+d*x = 0 ∧ b+d*y = 0 ∧ c+d*z = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1,
      by simpa using congrFun h 2⟩
  · rintro ⟨h₁, h₂, h₃⟩
    ext i
    fin_cases i <;> simp_all

/-- A linear coordinate equivalence sends the standard triple to any ordered
independent frame in dimension three. This statement is about actual vectors
and barycentric weights, with the frame order held fixed. -/
theorem frame_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : R3 ≃ₗ[ℝ] V) (x y z : ℝ) :
    StrictOrigin (E ![1,0,0]) (E ![0,1,0]) (E ![0,0,1]) (E ![x,y,z]) ↔
      x < 0 ∧ y < 0 ∧ z < 0 := by
  rw [← strict_iff_negative]
  unfold StrictOrigin Weights
  simp only [← E.map_smul, ← E.map_add, EmbeddingLike.map_eq_zero_iff, vector_iff]

/-- Oriented volume of three rays. -/
def det (u v w : R3) : ℝ :=
  u 0*(v 1*w 2-v 2*w 1) - u 1*(v 0*w 2-v 2*w 0) + u 2*(v 0*w 1-v 1*w 0)

/-- Cramer's signed minors for a fourth ray given in the retained frame. -/
theorem replacement_minors (u v w : R3) (x y z : ℝ) :
    let p := x • u + y • v + z • w
    det p v w = x * det u v w ∧ det u p w = y * det u v w ∧
      det u v p = z * det u v w := by
  dsimp [det]
  exact ⟨by ring, by ring, by ring⟩

/-- The determinant of the ligand tetrahedron relative to the retained-ray frame.
For a strict completion the positive factor preserves the frame's orientation. -/
theorem tetrahedron_det (u v w : R3) (x y z : ℝ) :
    let p := x • u + y • v + z • w
    det (u-p) (v-p) (w-p) = (1-x-y-z)*det u v w := by
  dsimp [det]
  ring

/-- Negative frame coordinates can be read without division as three negative
products of replacement minors with the nonzero reference minor. -/
theorem signed_minor_iff (u v w : R3) (x y z : ℝ) (h : det u v w ≠ 0) :
    let p := x • u + y • v + z • w
    det p v w * det u v w < 0 ∧ det u p w * det u v w < 0 ∧
      det u v p * det u v w < 0 ↔ x < 0 ∧ y < 0 ∧ z < 0 := by
  dsimp only
  obtain ⟨hx, hy, hz⟩ := replacement_minors u v w x y z
  have hp : 0 < det u v w * det u v w := mul_self_pos.mpr h
  rw [hx, hy, hz, mul_assoc, mul_assoc, mul_assoc]
  have neg (a : ℝ) : a*(det u v w*det u v w) < 0 ↔ a < 0 := by
    constructor
    · intro ha
      by_contra! hb
      exact (not_lt_of_ge (mul_nonneg hb hp.le)) ha
    · exact fun ha => mul_neg_of_neg_of_pos ha hp
  rw [neg, neg, neg]

end TetrahedralCoreCone
