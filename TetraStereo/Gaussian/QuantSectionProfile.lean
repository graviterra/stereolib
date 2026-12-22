import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graviterra — polynomial sections and optimal retained profiles

At one event, F j is the rank of leading coefficients in degree j.
Budgets may be real and all estimates use finite sums.
-/

noncomputable section
namespace Graviterra.QuantSection
open Finset

def volume (F : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, F j

/-- Total chain length through degree n. Constants are free. -/
def work (F : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, ((j : ℝ) + 1) * (F (j+1) - F j)

def Test (F : ℕ → ℝ) (a h : ℝ) : Prop :=
  ∀ n : ℕ, (n : ℝ) * a - volume F n ≤ h

def cap (F : ℕ → ℝ) (a : ℝ) (n : ℕ) := min a (F n)

variable {F C : ℕ → ℝ} {a h : ℝ}

theorem volume_eq (F d : ℕ → ℝ) (zero : d 0 = 0)
    (step : ∀ j, d (j+1) = d j + F j) (n : ℕ) : d n = volume F n := by
  induction n with
  | zero => simp [zero, volume]
  | succ n ih => rw [step, ih, volume, volume, sum_range_succ]

theorem work_eq (F : ℕ → ℝ) (n : ℕ) :
    work F n = (n : ℝ) * F n - volume F n := by
  induction n with
  | zero => simp [volume, work]
  | succ n ih =>
    unfold work volume at *
    rw [sum_range_succ, sum_range_succ F, ih, Nat.cast_succ]
    ring

lemma exhaust (H : Test F a h) {u : ℝ} (hu : ∀ i, F i ≤ u) : a ≤ u := by
  by_contra! lt
  obtain ⟨n, hn⟩ := exists_nat_gt (h / (a-u))
  have b := (div_lt_iff₀ (sub_pos.mpr lt)).mp hn
  rw [mul_sub] at b
  have v : volume F n ≤ (n : ℝ) * u := by
    simpa [volume] using
      (sum_le_sum (s := range n) (f := F) (g := fun _ => u) (fun i _ => hu i))
  linarith only [H n, v, b]

theorem cap_lub (H : Test F a h) : IsLUB (Set.range (cap F a)) a := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n,rfl⟩
    exact min_le_left _ _
  · intro u hu
    by_contra! ha
    apply ha.not_ge
    apply exhaust H
    intro n
    exact (min_le_iff.mp (show min a (F n) ≤ u from hu ⟨n,rfl⟩)).resolve_left ha.not_ge

/-- If the target was reached the next step costs zero.
Otherwise all earlier degrees were taken in full. -/
theorem cap_work (m : Monotone F) (H : Test F a h) (n : ℕ) :
    work (cap F a) n ≤ h := by
  induction n with
  | zero => simpa [work, volume] using H 0
  | succ n ih =>
    rcases le_total a (F n) with ha | ha
    · have hb := ha.trans (m (Nat.le_succ n))
      rw [work, sum_range_succ, show cap F a (n+1) = a from min_eq_left hb,
        show cap F a n = a from min_eq_left ha, sub_self, mul_zero, add_zero]
      exact ih
    · have eq : volume (cap F a) (n+1) = volume F (n+1) := by
        apply sum_congr rfl
        intro j hj
        exact min_eq_right ((m (Nat.le_of_lt_succ (mem_range.mp hj))).trans ha)
      rw [work_eq, eq]
      refine le_trans ?_ (H (n+1))
      exact sub_le_sub (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)) le_rfl

/-- Every feasible fractional selection obeys every section bound. -/
theorem selection_test (m : Monotone C) (le : ∀ i, C i ≤ F i)
    (mass : IsLUB (Set.range C) a) (budget : ∀ k, work C k ≤ h) :
    Test F a h := by
  intro n
  have cost (k : ℕ) (nk : n ≤ k) : (n : ℝ) * C k - volume F n ≤ h := by
    have step (i : ℕ) (ge : n ≤ i) (hi : i ≤ k) :
        volume C i - volume C n ≤ ((i : ℝ) - n) * C k := by
      induction i, ge using Nat.le_induction with
      | base => simp
      | succ i ge ih =>
        specialize ih (Nat.le_of_succ_le hi)
        unfold volume at ih ⊢
        rw [sum_range_succ, Nat.cast_succ]
        nlinarith only [ih, m (Nat.le_of_succ_le hi)]
    have d : volume C n ≤ volume F n := sum_le_sum fun i _ => le i
    have b := budget k
    rw [work_eq] at b
    nlinarith only [b, d, step k nk le_rfl]
  have nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  rcases nn.eq_or_lt with z | pos
  · simpa only [← z, zero_mul] using cost n le_rfl
  rw [sub_le_iff_le_add, mul_comm, ← le_div_iff₀ pos]
  apply mass.2
  rintro _ ⟨k,rfl⟩
  apply (le_div_iff₀ pos).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (m (le_max_right n k)) nn).trans
    (sub_le_iff_le_add.mp (cost (max n k) (le_max_left n k)))

theorem criterion (m : Monotone F) (upper : ∀ i, F i ≤ a) :
    Test F a h ↔ IsLUB (Set.range F) a ∧ ∀ k, work F k ≤ h := by
  constructor
  · intro H
    have eq : cap F a = F := funext fun i => min_eq_right (upper i)
    rw [← eq]
    exact ⟨cap_lub H, cap_work m H⟩
  · rintro ⟨mass, b⟩
    exact selection_test m (fun _ => le_rfl) mass b

#print axioms volume_eq
#print axioms work_eq
#print axioms cap_lub
#print axioms cap_work
#print axioms selection_test
#print axioms criterion

end Graviterra.QuantSection
end
