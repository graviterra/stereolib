import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Graviterra — recovering the primary distribution from polynomial kernel ranks

A profile records the rank w n of the kernel of the nth power. Index i
in the weight sequence denotes a primary block of length i + 1.
The result works without a bound on these lengths. Finite truncation,
the vanishing endpoint, and uniqueness are proved from the order axioms.
-/

noncomputable section
namespace Graviterra.Primary
open Filter Finset Topology

/-- The normalized kernel rank of power k on a block of length i + 1. -/
def share (k i : ℕ) : ℝ := (min k (i+1) : ℕ) / ((i:ℝ)+1)

theorem share_nonneg (k i : ℕ) : 0 ≤ share k i := by
  unfold share
  positivity

theorem share_of_le {i k : ℕ} (h : k ≤ i+1) :
    share k i = (k:ℝ) / ((i:ℝ)+1) := by
  simp only [share, min_eq_left h]

theorem share_full {i k : ℕ} (h : i+1 ≤ k) : share k i = 1 := by
  simp only [share, min_eq_right h, Nat.cast_add, Nat.cast_one]
  exact div_self (by positivity)

theorem share_le_one (k i : ℕ) : share k i ≤ 1 := by
  rw [share, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast min_le_right k (i+1)

theorem share_step (k i : ℕ) :
    share (k+1) i - share k i = if k ≤ i then 1 / ((i:ℝ)+1) else 0 := by
  split
  next h =>
    rw [share_of_le (Nat.succ_le_succ h), share_of_le (by omega), ← sub_div]
    simp
  next h => rw [share_full (by omega), share_full (by omega), sub_self]

theorem share_second (k i : ℕ) :
    ((k:ℝ)+1) * ((share (k+1) i - share k i) -
      (share (k+2) i - share (k+1) i)) = if i = k then 1 else 0 := by
  rw [share_step, share_step (k+1)]
  rcases lt_trichotomy i k with h|h|h
  · simp [not_le.mpr h, show ¬ k + 1 ≤ i by omega, h.ne]
  · subst i
    simp [show (k:ℝ) + 1 ≠ 0 by positivity]
  · simp [h.le, show k + 1 ≤ i by omega, h.ne']

structure Profile where
  w : ℕ → ℝ
  zero : w 0 = 0
  mono : Monotone w
  concave : ∀ n, w (n+2) - w (n+1) ≤ w (n+1) - w n
  bound : ∀ n, w n ≤ 1

namespace Profile
variable (P : Profile)

def step (n : ℕ) := P.w (n+1) - P.w n
def weight (n : ℕ) := ((n:ℝ)+1) * (P.step n - P.step (n+1))
def mass : ℝ := ∑' n, P.weight n

theorem nonneg (n : ℕ) : 0 ≤ P.w n :=
  P.zero ▸ P.mono (Nat.zero_le n)

theorem step_nonneg (n : ℕ) : 0 ≤ P.step n :=
  sub_nonneg.mpr (P.mono n.le_succ)

theorem weight_nonneg (n : ℕ) : 0 ≤ P.weight n :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (P.concave n))

theorem sum_step (n : ℕ) : ∑ i ∈ range n, P.step i = P.w n := by
  induction n with
  | zero => simp [P.zero]
  | succ n ih => rw [sum_range_succ, ih, step, add_sub_cancel]

theorem step_summable : Summable P.step :=
  summable_of_sum_range_le P.step_nonneg fun n => (P.sum_step n).trans_le (P.bound n)

theorem sum_weight (n : ℕ) :
    ∑ i ∈ range n, P.weight i = P.w n - (n:ℝ) * P.step n := by
  induction n with
  | zero => simp [P.zero]
  | succ n ih =>
    rw [sum_range_succ, ih, weight, Nat.cast_succ]
    unfold step
    ring

theorem weight_summable : Summable P.weight := by
  apply summable_of_sum_range_le P.weight_nonneg (c := 1)
  intro n
  rw [P.sum_weight]
  exact (sub_le_self _ (mul_nonneg (by positivity) (P.step_nonneg _))).trans (P.bound n)

theorem sum_mix {n k : ℕ} (h : k ≤ n) :
    ∑ i ∈ range n, P.weight i * share k i = P.w k - (k:ℝ) * P.step n := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [← P.sum_weight]
    exact sum_congr rfl (fun i hi => by rw [share_full (mem_range.mp hi), mul_one])
  | succ n hn ih =>
    rw [sum_range_succ, ih, weight, share_of_le (by omega)]
    have hn' : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

theorem recover (k : ℕ) : HasSum (fun i => P.weight i * share k i) (P.w k) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun i => mul_nonneg (P.weight_nonneg i) (share_nonneg k i)) _).2
  have hlim := P.step_summable.tendsto_atTop_zero
  have h : Tendsto (fun n => P.w k - (k:ℝ) * P.step n) atTop (𝓝 (P.w k)) := by
    simpa using (tendsto_const_nhds (x := P.w k)).sub (hlim.const_mul (k:ℝ))
  exact h.congr' ((eventually_ge_atTop k).mono fun _ hn => (P.sum_mix hn).symm)

theorem w_le_mass (k : ℕ) : P.w k ≤ P.mass := by
  rw [← (P.recover k).tsum_eq, mass]
  exact (P.recover k).summable.tsum_le_tsum
    (fun i => mul_le_of_le_one_right (P.weight_nonneg i) (share_le_one k i))
    P.weight_summable

theorem tendsto_mass : Tendsto P.w atTop (𝓝 P.mass) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    P.weight_summable.hasSum.tendsto_sum_nat tendsto_const_nhds ?_ P.w_le_mass
  intro n
  change ∑ i ∈ range n, P.weight i ≤ P.w n
  rw [P.sum_weight]
  exact sub_le_self _ (mul_nonneg (by positivity) (P.step_nonneg _))

theorem endpoint_zero :
    Tendsto (fun n : ℕ => (n:ℝ) * P.step n) atTop (𝓝 0) := by
  have h := P.tendsto_mass.sub P.weight_summable.hasSum.tendsto_sum_nat
  rw [show P.mass - (∑' i, P.weight i) = 0 by exact sub_self _] at h
  exact h.congr (fun n => by
    rw [P.sum_weight, sub_sub_cancel])

theorem mass_nonneg : 0 ≤ P.mass := P.zero ▸ P.w_le_mass 0

theorem mass_le_one : P.mass ≤ 1 :=
  le_of_tendsto P.tendsto_mass (Eventually.of_forall P.bound)

/-- A representation by nonnegative mixtures is unique even when lengths
are unbounded. In fact uniqueness does not require a sign assumption. -/
theorem unique {c : ℕ → ℝ}
    (h : ∀ k, HasSum (fun i => c i * share k i) (P.w k)) : c = P.weight := by
  funext k
  have t := (((h (k+1)).sub (h k)).sub ((h (k+2)).sub (h (k+1)))).mul_left ((k:ℝ)+1)
  have hterm (i : ℕ) :
      ((k:ℝ)+1) * ((c i * share (k+1) i - c i * share k i) -
        (c i * share (k+2) i - c i * share (k+1) i)) =
      if i = k then c k else 0 := by
    calc
      _ = c i * (((k:ℝ)+1) * ((share (k+1) i - share k i) -
          (share (k+2) i - share (k+1) i))) := by ring
      _ = _ := by rw [share_second]; split <;> simp_all only [mul_one, mul_zero]
  have t' : HasSum (fun i => if i = k then c k else 0) (P.weight k) := by
    exact t.congr (fun _ => sum_congr rfl (fun i _ => hterm i))
  simpa using t'.tsum_eq

theorem support_iff (k : ℕ) :
    0 < P.weight k ↔ P.step (k+1) < P.step k := by
  rw [weight, mul_pos_iff_of_pos_left (by positivity), sub_pos]

end Profile
end Graviterra.Primary

#print axioms Graviterra.Primary.Profile.recover
#print axioms Graviterra.Primary.Profile.tendsto_mass
#print axioms Graviterra.Primary.Profile.endpoint_zero
#print axioms Graviterra.Primary.Profile.unique
#print axioms Graviterra.Primary.Profile.support_iff
