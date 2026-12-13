import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # Extremal Bernoulli parameters with fixed total

The expectation of any payoff of the number of successes attains a
maximum with all strictly interior probabilities equal. Compactness
gives a maximizer with least sum of squares. For two interior coordinates
of fixed sum the objective is affine in their product. A negative slope
allows a strict gain at a boundary, and otherwise averaging the pair
preserves optimality while lowering the tie-breaker.
-/

namespace TetraStereo.Combinatorics.ContactRounding

open Finset

variable {I : Type*}

/-- Condition on the trials in list order, starting with n successes
already counted. The two terms use the failure and success probabilities. -/
noncomputable def trials (f : ℕ → ℝ) (p : I → ℝ) : List I → ℕ → ℝ
  | [], n => f n
  | i :: L, n => (1 - p i) * trials f p L n + p i * trials f p L (n + 1)

theorem trials_perm (f : ℕ → ℝ) (p : I → ℝ) {L K : List I} (h : L.Perm K) (n : ℕ) :
    trials f p L n = trials f p K n := by
  induction h generalizing n with
  | nil => rfl
  | cons i h ih => simp only [trials, ih]
  | swap i j L =>
    simp only [trials]
    ring
  | trans _ _ ih jk => exact (ih n).trans (jk n)

private theorem trials_congr (f : ℕ → ℝ) {p q : I → ℝ} (L : List I)
    (same : ∀ i ∈ L, q i = p i) (n : ℕ) : trials f q L n = trials f p L n := by
  induction L generalizing n with
  | nil => rfl
  | cons i L ih =>
    obtain ⟨eq, rest⟩ := List.forall_mem_cons.mp same
    rw [trials, trials, eq, ih rest, ih rest]

private theorem trials_continuous (f : ℕ → ℝ) (L : List I) (n : ℕ) :
    Continuous (fun p => trials f p L n) := by
  induction L generalizing n with
  | nil => exact continuous_const
  | cons i L ih =>
    exact ((continuous_const.sub (continuous_apply i)).mul (ih n)).add
      ((continuous_apply i).mul (ih (n + 1)))

/-- On a slice varying just two entries with fixed sum, the objective
difference is proportional to the product difference. -/
def PairForm (F : (I → ℝ) → ℝ) : Prop :=
  ∀ p i j, i ≠ j → ∃ c : ℝ, ∀ q : I → ℝ,
    (∀ k, k ≠ i → k ≠ j → q k = p k) → q i + q j = p i + p j →
      F q = F p + c * (q i * q j - p i * p j)

private theorem pair_equal {a b c : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (best : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → x + y = a + b →
      c * (x * y - a * b) ≤ 0 ∧
        (c * (x * y - a * b) = 0 → a ^ 2 + b ^ 2 ≤ x ^ 2 + y ^ 2)) : a = b := by
  obtain ⟨a0, a1⟩ := ha
  obtain ⟨b0, b1⟩ := hb
  by_contra ne
  by_cases neg : c < 0
  · have extreme : ∃ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧
        x + y = a + b ∧ x * y < a * b := by
      by_cases low : a + b ≤ 1
      · refine ⟨0, a + b, ⟨le_rfl, zero_le_one⟩, ⟨by linarith, low⟩, zero_add _, ?_⟩
        rw [zero_mul]
        exact mul_pos a0 b0
      · refine ⟨1, a + b - 1, ⟨zero_le_one, le_rfl⟩, ⟨by linarith, by linarith⟩, by ring, ?_⟩
        nlinarith [mul_pos (sub_pos.mpr a1) (sub_pos.mpr b1)]
    obtain ⟨x, y, hx, hy, sum, smaller⟩ := extreme
    exact (best x y hx hy sum).1.not_gt (mul_pos_of_neg_of_neg neg (sub_neg.mpr smaller))
  · let m := (a + b) / 2
    have hm : m ∈ Set.Icc (0 : ℝ) 1 := by dsimp [m]; constructor <;> linarith
    obtain ⟨upper, tie⟩ := best m m hm hm (by dsimp [m]; ring)
    have square := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
    have gain : 0 ≤ m * m - a * b := by dsimp [m]; nlinarith
    have bound := tie (le_antisymm upper (mul_nonneg (le_of_not_gt neg) gain))
    dsimp [m] at bound
    nlinarith

variable [Fintype I]

/-- Expected payoff for independent Bernoulli trials. -/
noncomputable def expectation (f : ℕ → ℝ) (p : I → ℝ) : ℝ :=
  trials f p univ.toList 0

theorem expectation_continuous (f : ℕ → ℝ) :
    Continuous (expectation (I := I) f) := trials_continuous f univ.toList 0

theorem expectation_pairForm (f : ℕ → ℝ) :
    PairForm (expectation (I := I) f) := by
  classical
  intro p i j ne
  let S := (univ.erase i).erase j
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨ne.symm, mem_univ _⟩
  have perm : univ.toList.Perm (i :: j :: S.toList) := by
    have h₁ := toList_insert (notMem_erase i (univ : Finset I))
    have h₂ := toList_insert (notMem_erase j (univ.erase i))
    rw [insert_erase (mem_univ _)] at h₁
    rw [insert_erase hj] at h₂
    exact h₁.trans (h₂.cons i)
  let r := trials f p S.toList
  refine ⟨r 0 - 2 * r 1 + r 2, ?_⟩
  intro q same sum
  have rest (n : ℕ) : trials f q S.toList n = r n := by
    apply trials_congr
    intro k hk
    obtain ⟨kj, ki, _⟩ := (show k ≠ j ∧ k ≠ i ∧ k ∈ univ by
      simpa only [S, mem_toList, mem_erase] using hk)
    exact same k ki kj
  unfold expectation
  rw [trials_perm f q perm, trials_perm f p perm]
  simp only [trials, rest]
  dsimp [r]
  rw [show q j = p i + p j - q i by linarith]
  ring

def feasible (I : Type*) [Fintype I] (t : ℝ) : Set (I → ℝ) :=
  {p | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1} ∩ {p | (∑ i, p i) = t}

theorem feasible_compact (t : ℝ) : IsCompact (feasible I t) := by
  have sum : Continuous (fun p : I → ℝ => ∑ i, p i) :=
    continuous_finset_sum _ (fun i _ => continuous_apply i)
  exact (isCompact_pi_infinite (fun _ : I => isCompact_Icc (a := (0 : ℝ)) (b := 1))).inter_right
    (isClosed_eq sum continuous_const)

theorem feasible_nonempty (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ Fintype.card I) :
    (feasible I t).Nonempty := by
  by_cases pos : 0 < (Fintype.card I : ℝ)
  · refine ⟨fun _ => t / Fintype.card I, fun _ => ⟨div_nonneg lo pos.le, ?_⟩, ?_⟩
    · exact (div_le_iff₀ pos).mpr (by simpa using hi)
    · change (∑ _ : I, t / (Fintype.card I : ℝ)) = t
      rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ pos.ne']
  · have zero : t = 0 := by linarith
    exact ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by simp [zero]⟩

private theorem sum_pair [DecidableEq I] (u : I → ℝ) (i j : I) (ne : i ≠ j) :
    (∑ k, u k) = (∑ k ∈ (univ.erase i).erase j, u k) + u j + u i := by
  rw [sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm, mem_univ j⟩), sum_erase_add _ _ (mem_univ _)]

/-- A continuous objective of the indicated pair form attains its maximum
with a single common value among all interior coordinates. -/
theorem maximum_pairForm (F : (I → ℝ) → ℝ) (cont : Continuous F) (pair : PairForm F)
    (t : ℝ) (existsP : (feasible I t).Nonempty) :
    ∃ p ∈ feasible I t, IsMaxOn F (feasible I t) p ∧
      ∀ i j, p i ∈ Set.Ioo (0 : ℝ) 1 → p j ∈ Set.Ioo (0 : ℝ) 1 → p i = p j := by
  classical
  have compact := feasible_compact (I := I) t
  obtain ⟨z, hz, best⟩ := compact.exists_isMaxOn existsP cont.continuousOn
  let norm := fun p : I → ℝ => ∑ i, (p i) ^ 2
  have contN : Continuous norm :=
    continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2)
  have tieSet := compact.inter_right (isClosed_eq cont (continuous_const (y := F z)))
  obtain ⟨p, ⟨hp, peq⟩, tie⟩ :=
    tieSet.exists_isMinOn ⟨z, hz, rfl⟩ contN.continuousOn
  change F p = F z at peq
  have maxP : IsMaxOn F (feasible I t) p := by
    apply isMaxOn_iff.mpr
    intro w hw
    rw [peq]
    exact isMaxOn_iff.mp best w hw
  refine ⟨p, hp, maxP, ?_⟩
  intro i j hi hj
  by_cases eq : i = j
  · rw [eq]
  obtain ⟨c, slope⟩ := pair p i j eq
  apply pair_equal (c := c) hi hj
  intro x y hx hy total
  let q := fun k => if k = i then x else if k = j then y else p k
  have qi : q i = x := by simp [q]
  have qj : q j = y := by simp [q, Ne.symm eq]
  have same (k : I) (ki : k ≠ i) (kj : k ≠ j) : q k = p k := by simp [q, ki, kj]
  have rest (u : ℝ → ℝ) :
      (∑ k ∈ (univ.erase i).erase j, u (q k)) = ∑ k ∈ (univ.erase i).erase j, u (p k) := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨kj, hk⟩ := mem_erase.mp hk
    rw [same k (mem_erase.mp hk).1 kj]
  have hq : q ∈ feasible I t := by
    constructor
    · intro k
      dsimp [q]
      split
      · exact hx
      split
      · exact hy
      · exact hp.1 k
    · change (∑ k, q k) = t
      have hsum : (∑ k, p k) = t := hp.2
      rw [sum_pair q i j eq, rest (fun a => a), qi, qj]
      rw [sum_pair p i j eq] at hsum
      linarith
  have val := slope q same (by rw [qi, qj, total])
  rw [qi, qj] at val
  have upper := isMaxOn_iff.mp maxP q hq
  constructor
  · linarith
  · intro flat
    have h := isMinOn_iff.mp tie q ⟨hq, show F q = F z by linarith⟩
    dsimp [norm] at h
    rw [sum_pair (fun k => p k ^ 2) i j eq, sum_pair (fun k => q k ^ 2) i j eq,
      rest (fun a => a ^ 2), qi, qj] at h
    linarith

/-- Any prescribed total between zero and the number of trials is allowed.
There is no convexity or monotonicity hypothesis on the payoff. -/
theorem bernoulli_maximum (f : ℕ → ℝ) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ Fintype.card I) :
    ∃ p ∈ feasible I t, IsMaxOn (expectation f) (feasible I t) p ∧
      ∀ i j, p i ∈ Set.Ioo (0 : ℝ) 1 → p j ∈ Set.Ioo (0 : ℝ) 1 → p i = p j :=
  maximum_pairForm _ (expectation_continuous f) (expectation_pairForm f) t
    (feasible_nonempty t lo hi)

/-- Expected payoff after k independent trials of common probability u,
starting with n deterministic successes. -/
noncomputable def binomial (f : ℕ → ℝ) (u : ℝ) : ℕ → ℕ → ℝ
  | 0, n => f n
  | k + 1, n => (1 - u) * binomial f u k n + u * binomial f u k (n + 1)

omit [Fintype I] in
private theorem group_trials (f : ℕ → ℝ) (p : I → ℝ) (u : ℝ)
    (types : ∀ i, p i = 0 ∨ p i = 1 ∨ p i = u) (s : Finset I) :
    ∃ j k : ℕ, j + k ≤ s.card ∧ (∑ i ∈ s, p i) = (j : ℝ) + k * u ∧
      ∀ n, trials f p s.toList n = binomial f u k (n + j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp, by simp [trials, binomial]⟩
  | @insert i s fresh ih =>
    obtain ⟨j, k, size, mass, eval⟩ := ih
    rw [card_insert_of_notMem fresh, sum_insert fresh, mass]
    have step := trials_perm f p (toList_insert fresh)
    rcases types i with h | h | h
    · exact ⟨j, k, by omega, by simp [h], fun n => by rw [step]; simp [trials, h, eval]⟩
    · refine ⟨j + 1, k, by omega, ?_, ?_⟩
      · simp only [Nat.cast_add, Nat.cast_one]
        rw [h]
        ring
      · intro n
        rw [step]
        simp [trials, h, eval, show n + 1 + j = n + (j + 1) by omega]
    · refine ⟨j, k + 1, by omega, ?_, ?_⟩
      · simp only [Nat.cast_add, Nat.cast_one]
        rw [h]
        ring
      · intro n
        rw [step, trials, h, eval, eval, binomial, show n + 1 + j = n + j + 1 by omega]

/-- Reduce the maximum to a shifted binomial expectation. There are j
certain successes, k common-probability trials and only failures otherwise.
The identity t = j + k u fixes u as soon as k is positive. -/
theorem binomial_maximum (f : ℕ → ℝ) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ Fintype.card I) :
    ∃ (j k : ℕ) (u : ℝ), j + k ≤ Fintype.card I ∧ u ∈ Set.Ioo (0 : ℝ) 1 ∧
      t = (j : ℝ) + k * u ∧ ∃ p ∈ feasible I t,
        IsMaxOn (expectation f) (feasible I t) p ∧ expectation f p = binomial f u k j := by
  obtain ⟨p, hp, best, interior⟩ := bernoulli_maximum (I := I) f t lo hi
  have common : ∃ u ∈ Set.Ioo (0 : ℝ) 1, ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1 → p i = u := by
    by_cases inner : ∃ j, p j ∈ Set.Ioo (0 : ℝ) 1
    · obtain ⟨j, hj⟩ := inner
      exact ⟨p j, hj, fun i h => interior i j h hj⟩
    · exact ⟨1 / 2, ⟨by linarith, by linarith⟩, fun i h => (inner ⟨i, h⟩).elim⟩
  obtain ⟨u, hu, eq⟩ := common
  have types (i : I) : p i = 0 ∨ p i = 1 ∨ p i = u := by
    obtain ⟨a, b⟩ := hp.1 i
    rcases a.eq_or_lt with e | m
    · exact Or.inl e.symm
    rcases b.eq_or_lt with e | n
    · exact Or.inr (Or.inl e)
    exact Or.inr (Or.inr (eq i ⟨m, n⟩))
  obtain ⟨j, k, size, mass, eval⟩ := group_trials f p u types univ
  rw [card_univ] at size
  have total : (∑ i, p i) = t := hp.2
  exact ⟨j, k, u, size, hu, total.symm.trans mass, p, hp, best,
    by simpa only [expectation, zero_add] using eval 0⟩

assert_kernel_only TetraStereo.Combinatorics.ContactRounding.trials_perm
assert_kernel_only TetraStereo.Combinatorics.ContactRounding.expectation_continuous
assert_kernel_only TetraStereo.Combinatorics.ContactRounding.expectation_pairForm
assert_kernel_only TetraStereo.Combinatorics.ContactRounding.feasible_compact
assert_kernel_only TetraStereo.Combinatorics.ContactRounding.feasible_nonempty
assert_kernel_only TetraStereo.Combinatorics.ContactRounding.maximum_pairForm
assert_kernel_only TetraStereo.Combinatorics.ContactRounding.bernoulli_maximum
assert_kernel_only TetraStereo.Combinatorics.ContactRounding.binomial_maximum

end TetraStereo.Combinatorics.ContactRounding
