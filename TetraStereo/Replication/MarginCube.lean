import TetraStereo.Replication.MarginCover
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform family of sign rows

The same list works in all directions and therefore at every word
length. A half-shift ensures every point on the auxiliary grid is nonzero.
-/

noncomputable section
namespace Replication.Margin
open Finset
variable {β : Type*} [Fintype β] [DecidableEq β]

private def grid {R : ℕ} (i : Fin (2*R+1)) := (i.val : ℝ) + 1/2 - R

private lemma grid_pos {R : ℕ} (i : Fin (2*R+1)) : 0 < |grid i| := by
  apply abs_pos.mpr
  unfold grid
  rcases le_or_gt R i.val with h|h
  · have he : (R : ℝ) ≤ i.val := by exact_mod_cast h
    linarith
  · have he : (i.val : ℝ) + 1 ≤ R := by exact_mod_cast (show i.val+1 ≤ R by omega)
    linarith

private lemma grid_close (R : ℕ) {u : ℝ} (hu : |u| ≤ (R : ℝ)) :
    ∃ i : Fin (2*R+1), |u-grid i| ≤ 1/2 := by
  have hu' := abs_le.mp hu
  have hn : 0 ≤ u+R := by linarith
  have hf := Nat.floor_le hn
  have hl := Nat.lt_floor_add_one (u+R)
  have hb : ⌊u+R⌋₊ < 2*R+1 := by
    apply Nat.lt_succ_of_le
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  refine ⟨⟨_,hb⟩, ?_⟩
  simp only [grid, abs_le]
  constructor <;> linarith

omit [Fintype β] in
lemma sign_abs (S : Finset β) (j : β) : |sign S j| = 1 := by
  unfold sign
  split <;> simp

private lemma extend_hit {R : ℕ} {u w : β → ℝ} {x z : ℝ} (hz : z < 1)
    (hz' : 0 ≤ z) (hl : (Fintype.card β : ℝ) ≤ (z-x)*R)
    (hu : ∑ j, |u j| = (R : ℝ)) (hw : ∀ j, |u j - w j| ≤ 1/2)
    {S : Finset β} (hh : hits z w S) : hits x u S := by
  have hnorm : ∑ j, |u j| ≤ ∑ j, (|w j|+1/2) :=
    sum_le_sum fun j _ => by linarith [abs_sub_abs_le_abs_sub (u j) (w j), hw j]
  have hdot : ∑ j, sign S j * w j ≤ ∑ j, (sign S j * u j + 1/2) := by
    apply sum_le_sum
    intro j _
    have h : |sign S j * (u j - w j)| ≤ 1/2 := by
      rw [abs_mul, sign_abs, one_mul]
      exact hw j
    rw [mul_sub] at h
    linarith [(abs_le.mp h).1]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hu] at hnorm hdot
  unfold hits at *
  rw [hu]
  have hd : (0 : ℝ) ≤ Fintype.card β := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_left hnorm hz',hh,hdot,hl,
    mul_le_mul_of_nonneg_right hz.le hd]

/-- A finite bound for simultaneous one-sided approximation of the
one-norm by maxima of sign rows. Equivalently these sign rows support
at least the factor x in every direction. -/
theorem cube_cover [Nonempty β] {k h m R : ℕ} {x z : ℝ}
    (hz : z < 1) (hz' : 0 ≤ z) (hR : 0 < R) (hl : (Fintype.card β : ℝ) ≤ (z-x)*R)
    (hh : FewErrors (Fintype.card β) k h z)
    (hn : (2*R+1)^Fintype.card β * (2^Fintype.card β - h)^m < (2^Fintype.card β)^m) :
    ∃ C : Fin m → Finset β, ∀ y : β → ℝ, 0 < ∑ j, |y j| → ∃ i, hits x y (C i) := by
  obtain ⟨C,hC⟩ := sign_cover (fun t : β → Fin (2*R+1) => fun j => grid (t j))
    (fun t => sum_pos (fun j _ => grid_pos (t j)) univ_nonempty) hz hh
    (m := m) (by rw [Fintype.card_fun, Fintype.card_fin]; exact hn)
  refine ⟨C, fun y hy => ?_⟩
  let c : ℝ := (R : ℝ) / ∑ j, |y j|
  have hc : 0 < c := div_pos (by positivity) hy
  let u (j : β) := c*y j
  have hu : ∑ j, |u j| = (R : ℝ) := by
    simp only [u, abs_mul, abs_of_pos hc, ← mul_sum]
    exact div_mul_cancel₀ _ hy.ne'
  have hu' (j : β) : |u j| ≤ (R : ℝ) := by
    rw [← hu]
    exact single_le_sum (f := fun j => |u j|) (fun _ _ => abs_nonneg _) (mem_univ _)
  choose t ht using fun j => grid_close R (hu' j)
  obtain ⟨i,hi⟩ := hC t
  have he := extend_hit hz hz' hl hu ht hi
  refine ⟨i, ?_⟩
  unfold hits at *
  simp only [u, abs_mul, abs_of_pos hc, ← mul_sum, mul_left_comm _ c] at he
  exact le_of_mul_le_mul_left he hc

#print axioms cube_cover

end Replication.Margin
