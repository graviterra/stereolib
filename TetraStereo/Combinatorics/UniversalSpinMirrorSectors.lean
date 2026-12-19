import TetraStereo.KernelOnly
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# What an untwisted spectrum misses in the four-site mirror family

The six scalar rows from `validation/check_spin_mirror_family.py` are the
input. The inequalities and moment identities hold for every real parameter.
This module does not derive the rows from matrices, prove a spatial
realization, or justify the assumed exchange law for a compound.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.MirrorSectors

inductive Sector
  | a0 | b0 | c1 | a1 | b1 | c2

open Sector

def A (t : ℝ) := -9 * t^2 / 4 + 3 * t / 4 + 3/4
def B (t : ℝ) := A (-t)
def C (t : ℝ) := 9 * t^2 / 4 - 3/4

/-- Energy, total spin, multiplicity and reflection sign, in that order. -/
def row (t : ℝ) : Sector → ℝ × ℕ × ℕ × ℝ
  | a0 => (A t - 6, 0, 1, -1)
  | b0 => (B t - 6, 0, 1,  1)
  | c1 => (C t - 6, 1, 3,  1)
  | a1 => (A t,     1, 3, -1)
  | b1 => (B t,     1, 3,  1)
  | c2 => (C t + 6, 2, 5,  1)

def energy (t : ℝ) (s : Sector) := (row t s).1

def total (t : ℝ) (f : ℝ → ℕ → ℝ → ℝ) : ℝ :=
  let term := fun s =>
    let (e, j, d, r) := row t s
    (d : ℝ) * f e j r
  term a0 + term b0 + term c1 + term a1 + term b1 + term c2

/-- Every statistic of energy and spin alone agrees, even beyond powers. -/
theorem untwisted (t : ℝ) (f : ℝ → ℕ → ℝ) :
    total t (fun e j _ => f e j) = total (-t) (fun e j _ => f e j) := by
  simp only [total, row, B, C, neg_neg, neg_sq]
  ring

def joint (t : ℝ) (k l : ℕ) : ℝ :=
  total t (fun e j _ => e^k * ((j : ℝ) * (j+1))^l)

theorem joint_eq (t : ℝ) (k l : ℕ) : joint t k l = joint (-t) k l :=
  untwisted t _

def twisted (t : ℝ) : ℝ := total t (fun e _ r => e * r)

theorem twisted_difference (t : ℝ) : twisted t - twisted (-t) = -12 * t := by
  simp [twisted, total, row, B, A, C]
  ring

def Ground (t : ℝ) (s : Sector) : Prop := ∀ r, energy t s ≤ energy t r

private theorem candidates (t : ℝ) (s : Sector) :
    Ground t s ↔ energy t s ≤ A t - 6 ∧ energy t s ≤ B t - 6 ∧ energy t s ≤ C t - 6 := by
  constructor
  · intro h
    exact ⟨h a0, h b0, h c1⟩
  · rintro ⟨ha, hb, hc⟩ r
    cases r <;> simp only [energy, row] at * <;> linarith

private theorem left (t : ℝ) : A t ≤ B t ∧ A t ≤ C t ↔ t ≤ -1/2 := by
  unfold B A C
  constructor
  · rintro ⟨h, h'⟩
    by_contra! ht
    have := mul_pos (show 0 < t + 1/2 by linarith) (show 0 < 2/3 - t by linarith)
    linarith
  · intro ht
    have := mul_nonneg (show 0 ≤ -1/2 - t by linarith) (show 0 ≤ 2/3 - t by linarith)
    constructor <;> linarith

private theorem right (t : ℝ) : B t ≤ A t ∧ B t ≤ C t ↔ 1/2 ≤ t := by
  have h := left (-t)
  simp only [B, neg_neg, C, neg_sq] at h ⊢
  exact h.trans (by constructor <;> intro <;> linarith)

private theorem middle (t : ℝ) : C t ≤ A t ∧ C t ≤ B t ↔ -1/2 ≤ t ∧ t ≤ 1/2 := by
  unfold B A C
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · by_contra! ht
      have := mul_pos (show 0 < -1/2 - t by linarith) (show 0 < 2/3 - t by linarith)
      linarith
    · by_contra! ht
      have := mul_pos (show 0 < t - 1/2 by linarith) (show 0 < 2/3 + t by linarith)
      linarith
  · rintro ⟨hl, hr⟩
    have := mul_nonneg (show 0 ≤ t + 1/2 by linarith) (show 0 ≤ 2/3 - t by linarith)
    have := mul_nonneg (show 0 ≤ 1/2 - t by linarith) (show 0 ≤ 2/3 + t by linarith)
    constructor <;> linarith

/-- Exactly the odd singlet, even singlet and even triplet can minimize.
The closed intervals retain both rows at either crossing. -/
theorem ground_iff (t : ℝ) (s : Sector) :
    Ground t s ↔ (s = a0 ∧ t ≤ -1/2) ∨ (s = b0 ∧ 1/2 ≤ t) ∨
      (s = c1 ∧ -1/2 ≤ t ∧ t ≤ 1/2) := by
  rw [candidates]
  cases s <;> simp [energy, row, -one_div]
  · exact left t
  · exact right t
  · exact middle t
  all_goals intros; linarith

theorem left_tie (s : Sector) : Ground (-1/2) s ↔ s = a0 ∨ s = c1 := by
  norm_num [ground_iff]

theorem right_tie (s : Sector) : Ground (1/2) s ↔ s = b0 ∨ s = c1 := by
  norm_num [ground_iff]

assert_kernel_only untwisted
assert_kernel_only joint_eq
assert_kernel_only twisted_difference
assert_kernel_only ground_iff
assert_kernel_only left_tie
assert_kernel_only right_tie

end TetraStereo.Combinatorics.SpinReturn.MirrorSectors
