import TetraStereo.KernelOnly
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

/-- A cell is an occupied fraction, in units of one intersection. -/
abbrev Grid (p q : ℕ) := Fin p → Fin q → ℝ
def Legal (z : Grid p q) := ∀ i j, 0 ≤ z i j ∧ z i j ≤ 1
def tr (z : Grid p q) : Grid q p := fun j i => z i j
def rev (z : Grid p q) : Grid p q := fun i j => 1 - z i j
def row (z : Grid p q) (i : Fin p) := ∑ j, z i j
def mass (z : Grid p q) := ∑ i, row z i
def energy (z : Grid p q) := ∑ i, row z i ^ 2
def cube (z : Grid p q) := ∑ i, row z i ^ 3
def splitMass (z : Grid p q) (i : Fin p) := row z i ^ 2 - ∑ j, z i j ^ 2
def den (z : Grid p q) := ∑ i, row z i * splitMass z i
def num (z : Grid p q) := ∑ i, row z i ^ 2 * splitMass z i
def level (z : Grid p q) := num z / den z
def score (z : Grid p q) (a : ℝ) := (a-1)*(a-level z)
def limit (p q : ℕ) : ℝ := ((p:ℝ) + q - 2) / 2
def loss (z : Grid p q) (K : Finset (Fin p)) : ℝ :=
  mass z + K.card * (q:ℝ) - 2 * ∑ i ∈ K, row z i
structure Near (z : Grid p q) (K : Finset (Fin p)) : Prop where
  lo : 0 < K.card
  hi : K.card < p
  close : loss z K < limit p q

variable {z : Grid p q}

@[simp] theorem tr_tr (z : Grid p q) : tr (tr z) = z := rfl
@[simp] theorem tr_rev (z : Grid p q) : tr (rev z) = rev (tr z) := rfl
@[simp] theorem rev_rev (z : Grid p q) : rev (rev z) = z := by
  funext i j
  simp [rev]
@[simp] theorem mass_tr (z : Grid p q) : mass (tr z) = mass z := by
  unfold mass row tr
  rw [sum_comm]
@[simp] theorem row_rev (z : Grid p q) (i : Fin p) : row (rev z) i = q - row z i := by
  simp [row,rev,sum_sub_distrib]
@[simp] theorem mass_rev (z : Grid p q) : mass (rev z) = p * (q:ℝ) - mass z := by
  simp [mass,sum_sub_distrib]
theorem Legal.tr' (hz : Legal z) : Legal (tr z) := fun j i => hz i j
theorem Legal.rev' (hz : Legal z) : Legal (rev z) := fun i j =>
  ⟨sub_nonneg.mpr (hz i j).2,sub_le_self _ (hz i j).1⟩
theorem Legal.pos (hz : Legal z) (i : Fin p) : 0 ≤ row z i :=
  sum_nonneg fun j _ => (hz i j).1
theorem Legal.le (hz : Legal z) (i : Fin p) : row z i ≤ q := by
  simpa using sum_le_sum (s := univ) (fun j _ => (hz i j).2)
theorem Legal.mass (hz : Legal z) : 0 ≤ Four.mass z := sum_nonneg fun i _ => hz.pos i
theorem Near.rev' {K : Finset (Fin p)} (h : Near z K) : Near (rev z) Kᶜ := by
  have k := h.lo
  have l := h.hi
  refine ⟨by rw [card_compl,Fintype.card_fin]; omega,by rw [card_compl,Fintype.card_fin]; omega,?_⟩
  have a := h.close
  have b : (∑ i ∈ K, row z i) + ∑ i ∈ Kᶜ, row z i = mass z := sum_add_sum_compl K _
  unfold loss at *
  simp only [mass_rev,row_rev,sum_sub_distrib,sum_const,nsmul_eq_mul,card_compl,
    Fintype.card_fin,Nat.cast_sub l.le]
  linarith only [a,b]
theorem Near.bounds {K : Finset (Fin p)} (h : Near z K) (hz : Legal z) :
    (K.card:ℝ)*q - limit p q < mass z ∧ mass z < K.card*(q:ℝ) + limit p q := by
  have a := h.close
  unfold loss at a
  have b : ∑ i ∈ K, row z i ≤ mass z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hz.pos i)
  have c : ∑ i ∈ K, row z i ≤ K.card*(q:ℝ) := by
    simpa using sum_le_sum (s := K) (fun i _ => hz.le i)
  constructor <;> linarith only [a,b,c]

end
end TetraStereo.Four
