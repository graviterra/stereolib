import TetraStereo.Gaussian.PrimaryAgreement

/-!
# Graviterra — greedy allocation for countably many marginal values

Each polynomial supplies a decreasing list of nonnegative unit prices.
A finite multiset records the chosen initial lengths. A largest remaining
price always exists, including the all-zero case. The cutoff certificate
bounds even arbitrary real allocations when each response curve has the
corresponding supporting lines.
-/

noncomputable section
namespace Graviterra.Primary
open Finset
variable {ι : Type*} [DecidableEq ι]

structure Prices (ι : Type*) where
  value : ι → ℕ → ℝ
  nonneg : ∀ i n, 0 ≤ value i n
  anti : ∀ i, Antitone (value i)
  start : Summable (fun i => value i 0)

namespace Prices
variable (P : Prices ι)

def Top (m : Multiset ι) : Prop :=
  ∀ i j k, k < m.count i → P.value j (m.count j) ≤ P.value i k

theorem remaining [Nonempty ι] (m : Multiset ι) :
    ∃ i, ∀ j, P.value j (m.count j) ≤ P.value i (m.count i) :=
  exists_max_summable (fun _ => P.nonneg _ _) (Summable.of_nonneg_of_le
    (fun _ => P.nonneg _ _) (fun j => P.anti j (Nat.zero_le _)) P.start)

theorem insert {m : Multiset ι} (h : P.Top m) {a : ι}
    (ha : ∀ j, P.value j (m.count j) ≤ P.value a (m.count a)) :
    P.Top (a ::ₘ m) := by
  intro i j k hk
  have e : m.count j ≤ (a ::ₘ m).count j := by
    by_cases hj : j = a
    · simp [hj]
    simp [Multiset.count_cons_of_ne hj]
  apply (P.anti j e).trans
  by_cases hi : i = a
  · subst i
    rw [Multiset.count_cons_self] at hk
    exact (ha j).trans (P.anti a (Nat.le_of_lt_succ hk))
  rw [Multiset.count_cons_of_ne hi] at hk
  exact h i j k hk

theorem exists_top [Nonempty ι] (h : ℕ) : ∃ m : Multiset ι, m.card = h ∧ P.Top m := by
  induction h with
  | zero => exact ⟨0,rfl,by intro i j k hk; simp at hk⟩
  | succ h ih =>
    obtain ⟨m, hm, ht⟩ := ih
    obtain ⟨a, ha⟩ := P.remaining m
    exact ⟨a ::ₘ m, by rw [Multiset.card_cons,hm],P.insert ht ha⟩

/-- A unit price is the exact increment and gives a supporting line at
every nonnegative real input. -/
structure Supports (G : ι → ℝ → ℝ) : Prop where
  zero : ∀ i, G i 0 = 0
  nonneg : ∀ i x, 0 ≤ x → 0 ≤ G i x
  step : ∀ i (k : ℕ), G i ((k:ℝ)+1) - G i k = P.value i k
  line : ∀ i (k : ℕ) x, 0 ≤ x → G i x - G i k ≤ P.value i k * (x-k)

variable {P} {G : ι → ℝ → ℝ} {m : Multiset ι}

theorem Supports.cutoff [Nonempty ι] (H : P.Supports G) (h : P.Top m) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ i x, 0 ≤ x → G i x - G i (m.count i) ≤ c * (x - m.count i) := by
  obtain ⟨a, ha⟩ := P.remaining m
  refine ⟨_,P.nonneg a (m.count a), ?_⟩
  intro i x hx
  by_cases hi : (m.count i : ℝ) ≤ x
  · exact (H.line i _ x hx).trans (mul_le_mul_of_nonneg_right (ha i) (sub_nonneg.mpr hi))
  have q := lt_of_not_ge hi
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (show m.count i ≠ 0 from fun e => by rw [e,Nat.cast_zero] at q; exact q.not_ge hx)
  have le := h i a k (by omega)
  have t := mul_le_mul_of_nonpos_right le (sub_nonpos.mpr q.le)
  rw [hk,Nat.cast_succ] at t ⊢
  linarith only [H.line i k x hx, H.step i k, t]

def payoff (G : ι → ℝ → ℝ) (m : Multiset ι) :=
  ∑ i ∈ m.toFinset, G i (m.count i)

theorem Supports.payoff_eq (H : P.Supports G) {s : Finset ι} (hs : m.toFinset ⊆ s) :
    payoff G m = ∑ i ∈ s, G i (m.count i) := by
  unfold payoff
  apply sum_subset hs
  intro i _ hi
  rw [Multiset.count_eq_zero_of_notMem (fun hi' => hi (Multiset.mem_toFinset.mpr hi')),
    Nat.cast_zero,H.zero]

theorem Supports.optimal [Nonempty ι] (H : P.Supports G) (h : P.Top m)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cost : ∀ s : Finset ι, ∑ i ∈ s, x i ≤ (m.card:ℝ)) :
    ∀ s : Finset ι, ∑ i ∈ s, G i (x i) ≤ payoff G m := by
  obtain ⟨c,hc,cut⟩ := H.cutoff h
  intro s
  let t := s ∪ m.toFinset
  have sm : m.toFinset ⊆ t := subset_union_right
  have st : s ⊆ t := subset_union_left
  have n : ∑ i ∈ t, (m.count i:ℝ) = (m.card:ℝ) := by
    rw [← Nat.cast_sum, Multiset.sum_count_eq_card (fun i hi => sm
      (Multiset.mem_toFinset.mpr hi))]
  have e := sum_le_sum (s := t) (fun i _ => cut i (x i) (hx i))
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, n] at e
  apply (sum_le_sum_of_subset_of_nonneg st (fun i _ _ => H.nonneg i _ (hx i))).trans
  rw [H.payoff_eq sm]
  exact sub_nonpos.mp (e.trans (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (cost t))))

theorem Supports.optimal_sum [Nonempty ι] (H : P.Supports G) (h : P.Top m)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cost : ∀ s : Finset ι, ∑ i ∈ s, x i ≤ (m.card:ℝ)) :
    ∑' i, G i (x i) ≤ payoff G m :=
  Real.tsum_le_of_sum_le (fun i => H.nonneg i _ (hx i)) (H.optimal h x hx cost)

omit [DecidableEq ι] in
theorem Supports.telescope (H : P.Supports G) (i : ι) (n : ℕ) :
    ∑ k ∈ range n, P.value i k = G i (n:ℝ) := by
  induction n with
  | zero => simp [H.zero]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, ← H.step]
    ring

theorem Supports.value (H : P.Supports G) (m : Multiset ι) :
    payoff G m = ∑ i ∈ m.toFinset, ∑ k ∈ range (m.count i), P.value i k :=
  sum_congr rfl (fun i _ => (H.telescope i _).symm)

end Prices
end Graviterra.Primary

#print axioms Graviterra.Primary.Prices.exists_top
#print axioms Graviterra.Primary.Prices.Supports.optimal_sum
#print axioms Graviterra.Primary.Prices.Supports.value
