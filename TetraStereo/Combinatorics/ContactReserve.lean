import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import TetraStereo.Combinatorics.ContactFlow

/-! # Cut capacity for bounded integer demands

Only the smaller shore of a cut needs to be checked for zero-sum demands.
Degree parity allows its guaranteed capacity to fall one short of the sum
of the individual demand bounds. The stated doubled capacity for orders
at least seven gives this allowance for singleton shores and the full
demand bound on every larger shore.
-/

namespace TetraStereo.Combinatorics.ContactReserve

open Finset ContactEuler ContactFlow

variable {V : Type*} [DecidableEq V] [Fintype V]
    {es : List (V × V)} {f : V → ℤ}

theorem cut_compl (es : List (V × V)) (S : Finset V) : cut es Sᶜ = cut es S := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases a : e.1 ∈ S <;> by_cases b : e.2 ∈ S <;> simp [cut, crosses, a, b, ih]

/-- Even unequal vertex bounds are allowed. A deficit of one on the smaller
shore cannot violate the cut test, since the demand and the cut have the
same parity. -/
theorem reserve (b : V → ℤ) (zero : (∑ i, f i) = 0) (parity : DegreeParity es f)
    (demands : ∀ i, |f i| ≤ b i)
    (room : ∀ S : Finset V, S.Nonempty → S.card ≤ Fintype.card V / 2 →
      (∑ i ∈ S, b i) - 1 ≤ cut es S) :
    Signed es f := by
  have small (S : Finset V) (size : S.card ≤ Fintype.card V / 2) :
      |∑ i ∈ S, f i| ≤ cut es S := by
    rcases S.eq_empty_or_nonempty with rfl | nonempty
    · have h := cut_compl es (∅ : Finset V)
      simpa [cut_univ] using h.le
    have cap := room S nonempty size
    have high : (∑ i ∈ S, f i) ≤ ∑ i ∈ S, b i :=
      sum_le_sum fun i _ => (abs_le.mp (demands i)).2
    have low : (∑ i ∈ S, -b i) ≤ ∑ i ∈ S, f i :=
      sum_le_sum fun i _ => (abs_le.mp (demands i)).1
    rw [sum_neg_distrib] at low
    have congr := cut_parity parity S
    rw [abs_le]
    omega
  apply (signed_iff_cuts es f).mpr
  refine ⟨parity, fun S => ?_⟩
  by_cases short : S.card ≤ Fintype.card V / 2
  · exact small S short
  have size := card_compl_add_card S
  have h := small Sᶜ (by omega)
  rw [cut_compl, abs_le] at h
  have eq := sum_add_sum_compl S f
  rw [abs_le]
  omega

/-- With a uniform bound g+1, singleton cuts only need g edges. -/
theorem uniform_reserve (g : ℤ) (zero : (∑ i, f i) = 0) (parity : DegreeParity es f)
    (demands : ∀ i, |f i| ≤ g + 1) (single : ∀ i, g ≤ cut es {i})
    (many : ∀ S : Finset V, 2 ≤ S.card → S.card ≤ Fintype.card V / 2 →
      (S.card : ℤ) * (g + 1) - 1 ≤ cut es S) :
    Signed es f := by
  apply reserve (fun _ => g + 1) zero parity demands
  intro S ne short
  rw [sum_const, nsmul_eq_mul]
  by_cases large : 2 ≤ S.card
  · exact many S large short
  have positive := card_pos.mpr ne
  obtain ⟨i, rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  simpa using single i

def radius (v : ℕ) : ℕ := (v - 1) / 2

/-- Twice the proposed lower bound on the number of crossing edges for
a shore of size s opposite t vertices. All divisions round down. -/
def twiceCapacity (s t : ℕ) : ℕ :=
  s * (if (s + t) % 2 = 0 then t - 2 else t) +
    s * (s - 1) * ((t - 1) ^ 2 / 4)

theorem single_capacity (t : ℕ) (order : 7 ≤ 1 + t) :
    2 * radius (1 + t) ≤ twiceCapacity 1 t + 1 := by
  unfold twiceCapacity radius
  split <;> simp <;> omega

/-- Larger shores have at least the full required doubled capacity.
For t at least five the floor term is at least four. The only remaining
pairs of sizes are (3,4) and (4,4). -/
theorem many_capacity (s t : ℕ) (many : 2 ≤ s) (short : s ≤ t) (order : 7 ≤ s + t) :
    2 * (s * (radius (s + t) + 1)) ≤ twiceCapacity s t := by
  by_cases large : 5 ≤ t
  · have floor : 4 ≤ (t - 1) ^ 2 / 4 := by
      have h := Nat.pow_le_pow_left (show 4 ≤ t - 1 by omega) 2
      omega
    have gain : s + 2 ≤ (s - 1) * ((t - 1) ^ 2 / 4) := by
      have h := Nat.mul_le_mul_left (s - 1) floor
      omega
    have unitBound : 2 * (radius (s + t) + 1) ≤
        (if (s + t) % 2 = 0 then t - 2 else t) + (s - 1) * ((t - 1) ^ 2 / 4) := by
      unfold radius
      split <;> omega
    unfold twiceCapacity
    rw [Nat.mul_left_comm 2 s, Nat.mul_assoc s (s - 1), ← Nat.mul_add]
    exact Nat.mul_le_mul_left s unitBound
  · have four : t = 4 := by omega
    subst t
    rcases (show s = 3 ∨ s = 4 by omega) with rfl | rfl <;> decide

/-- Pass from a doubled estimate to the one-unit reserve, using integrality
when the doubled capacity is odd. -/
theorem rounded_capacity (s t : ℕ) (pos : 1 ≤ s) (short : s ≤ t) (order : 7 ≤ s + t)
    (c : ℤ) (cap : (twiceCapacity s t : ℤ) ≤ 2 * c) :
    (s : ℤ) * ((radius (s + t) : ℤ) + 1) - 1 ≤ c := by
  by_cases many : 2 ≤ s
  · have h : 2 * ((s : ℤ) * ((radius (s + t) : ℤ) + 1)) ≤ (twiceCapacity s t : ℤ) := by
      exact_mod_cast many_capacity s t many short order
    omega
  · have one : s = 1 := by omega
    subst s
    have h := single_capacity t order
    omega

/-- The capacity estimate alone, together with total demand, degree parity
and the individual bounds, guarantees an orientation in the original order. -/
theorem orientation_of_capacity (order : 7 ≤ Fintype.card V)
    (zero : (∑ i, f i) = 0) (parity : DegreeParity es f)
    (demands : ∀ i, |f i| ≤ (radius (Fintype.card V) : ℤ) + 1)
    (capacity : ∀ S : Finset V, S.Nonempty → S.card ≤ Fintype.card V / 2 →
      (twiceCapacity S.card Sᶜ.card : ℤ) ≤ 2 * cut es S) :
    ∃ signs : List ℤ, signs.length = es.length ∧ (∀ s ∈ signs, Sign s) ∧
      ∀ v, f v = (List.zipWith (fun s e => s * incidence e v) signs es).sum := by
  apply (signed_iff_list es f).mp
  apply reserve (fun _ => (radius (Fintype.card V) : ℤ) + 1) zero parity demands
  intro S ne short
  rw [sum_const, nsmul_eq_mul]
  have sizes : S.card + Sᶜ.card = Fintype.card V := by
    rw [add_comm, card_compl_add_card]
  have h := rounded_capacity S.card Sᶜ.card (card_pos.mpr ne)
    (by omega) (by omega) _ (capacity S ne short)
  rwa [sizes] at h

assert_kernel_only TetraStereo.Combinatorics.ContactReserve.cut_compl
assert_kernel_only TetraStereo.Combinatorics.ContactReserve.reserve
assert_kernel_only TetraStereo.Combinatorics.ContactReserve.uniform_reserve
assert_kernel_only TetraStereo.Combinatorics.ContactReserve.single_capacity
assert_kernel_only TetraStereo.Combinatorics.ContactReserve.many_capacity
assert_kernel_only TetraStereo.Combinatorics.ContactReserve.rounded_capacity
assert_kernel_only TetraStereo.Combinatorics.ContactReserve.orientation_of_capacity

end TetraStereo.Combinatorics.ContactReserve
