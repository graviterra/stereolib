import TetraStereo.KernelOnly
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Integer bounds on the second moment of a vector of residue counts

These inequalities do not assume independent errors or uniform corruption.
The selected set and its complement may be empty.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic

open Finset

variable {p : ℕ}

/-- Apply Cauchy–Schwarz separately in each half of the partition. -/
theorem moment_lower (c : Fin p → ℕ) (K : Finset (Fin p)) :
    K.card * (p-K.card) * (∑ i, (c i)^2) ≥
      (p-K.card) * (∑ i ∈ K, c i)^2 + K.card * ((∑ i, c i) - ∑ i ∈ K, c i)^2 := by
  have cs (s : Finset (Fin p)) : (∑ i ∈ s, c i)^2 ≤ s.card * ∑ i ∈ s, (c i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) c
  have right := cs Kᶜ
  rw [card_compl,Fintype.card_fin] at right
  rw [← sum_add_sum_compl K c,Nat.add_sub_cancel_left,
    ← sum_add_sum_compl K (fun i => (c i)^2)]
  exact (Nat.add_le_add (Nat.mul_le_mul_left (p-K.card) (cs K))
    (Nat.mul_le_mul_left K.card right)).trans_eq (by ring)

/-- On the side of the mean where the selected set is enriched, a lower
bound for its mass suffices. The proof keeps every quantity integral. -/
private theorem mass_mono {k p u v w : ℕ} (size : k ≤ p)
    (low : u ≤ v) (high : v ≤ w) (side : k*w ≤ p*u) :
    (p-k)*u^2 + k*(w-u)^2 ≤ (p-k)*v^2 + k*(w-v)^2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le size
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le low
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le high
  rw [show k+j-k = j by omega,show u+t+b-u = t+b by omega,
    show u+t+b-(u+t) = b by omega]
  have m : k*(t+b) ≤ j*u := by
    rw [Nat.add_assoc,Nat.mul_add,Nat.add_mul] at side
    exact Nat.le_of_add_le_add_left side
  calc
    _ ≤ j*u^2 + k*b^2 + 2*t*(k*(t+b)) := by
      rw [show j*u^2 + k*b^2 + 2*t*(k*(t+b)) =
        j*u^2 + k*(t+b)^2 + k*t^2 by ring]
      exact Nat.le_add_right _ _
    _ ≤ j*u^2 + k*b^2 + 2*t*(j*u) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ m) _
    _ ≤ _ := by
      rw [show j*(u+t)^2 + k*b^2 = j*u^2 + k*b^2 + 2*t*(j*u) + j*t^2 by ring]
      exact Nat.le_add_right _ _

/-- Twice the selected mass permits half-integer bounds without rounding. -/
theorem moment_lower_mono (c : Fin p → ℕ) (K : Finset (Fin p)) {a₀ : ℕ}
    (low : a₀ ≤ 2*(∑ i ∈ K, c i)) (side : 2*K.card*(∑ i, c i) ≤ p*a₀) :
    4*K.card*(p-K.card)*(∑ i, (c i)^2) ≥
      (p-K.card)*a₀^2 + K.card*(2*(∑ i, c i)-a₀)^2 := by
  have size : K.card ≤ p := by simpa using K.card_le_univ
  have sub : (∑ i ∈ K, c i) ≤ (∑ i, c i) := by
    rw [← sum_add_sum_compl K c]
    exact Nat.le_add_right _ _
  rw [Nat.mul_comm 2 K.card,Nat.mul_assoc] at side
  have e := mass_mono size low (Nat.mul_le_mul_left 2 sub) side
  rw [← Nat.mul_sub_left_distrib] at e
  apply le_trans e
  have m := Nat.mul_le_mul_left 4 (moment_lower c K)
  convert m using 1 <;> ring

/-- Compare each count to the base cap plus its own excess. Concentrating
all excess in one residue is allowed by the upper bound. -/
theorem moment_upper (c add : Fin p → ℕ) {r : ℕ} (cap : ∀ i, c i ≤ r + add i) :
    (∑ i, (c i)^2) ≤ r*((∑ i, c i) + (∑ i, add i)) + (∑ i, add i)^2 := by
  have each (i : Fin p) : (c i)^2 ≤ r*(c i + add i) + (add i)^2 := by
    calc
      _ ≤ (r + add i)*c i := by rw [pow_two]; exact Nat.mul_le_mul_right _ (cap i)
      _ = r*c i + add i*c i := Nat.add_mul _ _ _
      _ ≤ r*c i + add i*(r + add i) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (cap i)) _
      _ = _ := by ring
  have bound := sum_le_sum (s := univ) (fun i _ => each i)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib] at bound
  exact bound.trans (Nat.add_le_add_left (sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.zero_le _)) _)

assert_kernel_only moment_lower
assert_kernel_only moment_lower_mono
assert_kernel_only moment_upper
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
