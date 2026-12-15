import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import TetraStereo.KernelOnly

/-!
# The prescribed exponents and disjoint corrections

The strip has 12m rail steps. Code i+1 is the direction of rail step i.
A repair uses codes 0,1,2,3 for exponents −1,0,1,2, with one virtual
direction at either end. The original prescription uses exponents 0,…,6.
The index of a sign is the index of the preceding step, starting at zero.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

def expo (m i : ℕ) : ℕ :=
  if i % 2 = 0 then
    if i < 2*m then 0 else if i < 6*m then 2 else if i < 10*m then 4 else 6
  else
    if i < 4*m then 1 else if i < 8*m then 3 else 5

def target (m i : ℕ) : Bool := decide (expo m i < expo m (i+1))

theorem expo_adjacent {m i : ℕ} :
    expo m i + 1 = expo m (i+1) ∨ expo m (i+1) + 1 = expo m i := by
  unfold expo
  split_ifs <;> omega

/-- Three intervals where the upper extreme may occur, and three
where the lower extreme may occur. Adjacent subblocks leave a buffer. -/
def High (m a i : ℕ) : Prop :=
  (2*m ≤ i ∧ i < 2*m+2*a) ∨ (6*m ≤ i ∧ i < 6*m+2*a) ∨
  (10*m ≤ i ∧ i < 10*m+2*a)

def Low (m a i : ℕ) : Prop :=
  (2*m+2*a+16 < i ∧ i ≤ 4*m) ∨ (6*m+2*a+16 < i ∧ i ≤ 8*m) ∨
  (10*m+2*a+16 < i ∧ i ≤ 12*m)

instance (m a i : ℕ) : Decidable (High m a i) := by unfold High; infer_instance
instance (m a i : ℕ) : Decidable (Low m a i) := by unfold Low; infer_instance

def repair (m a i : ℕ) : ℕ :=
  if i % 2 = 1 then if High m a i then 3 else 1
  else if Low m a i then 0 else 2

theorem repair_small (m a i : ℕ) : repair m a i < 4 := by
  unfold repair
  split_ifs <;> decide

theorem extremes {m a i j : ℕ} (ha : a + 9 ≤ m)
    (hij : i ≤ j + 10) (hji : j ≤ i + 10) (hl : Low m a i) (hh : High m a j) : False := by
  unfold High at hh
  unfold Low at hl
  omega

theorem repair_window {m a i j : ℕ} (ha : a + 9 ≤ m)
    (hij : i ≤ j + 10) (hji : j ≤ i + 10) (hi : repair m a i = 0) :
    repair m a j ≠ 3 := by
  have hl : Low m a i := by unfold repair at hi; split_ifs at hi; assumption
  have hh : ¬High m a j := fun h => extremes ha hij hji hl h
  unfold repair
  split_ifs <;> first | contradiction | decide

theorem repair_adjacent {m a : ℕ} (ha : a + 9 ≤ m) (i : ℕ) :
    repair m a i + 1 = repair m a (i+1) ∨ repair m a (i+1) + 1 = repair m a i := by
  have h₁ := repair_window (i := i) (j := i+1) ha (by omega) (by omega)
  have h₂ := repair_window (i := i+1) (j := i) ha (by omega) (by omega)
  unfold repair at *
  split_ifs at * <;> omega

/-- Sign i can change only at these block-relative indices. -/
def Affected (m a i : ℕ) : Prop :=
  (2*m+2*a ≤ i+1 ∧ i+1 ≤ 2*m+2*a+16) ∨
  (6*m+2*a ≤ i+1 ∧ i+1 ≤ 6*m+2*a+16) ∨
  (10*m+2*a ≤ i+1 ∧ i+1 ≤ 10*m+2*a+16)

def corrected (m a i : ℕ) : Bool := decide (repair m a (i+1) < repair m a (i+2))

set_option maxHeartbeats 1000000 in
theorem unchanged {m a i : ℕ} (ha : a + 9 ≤ m) (hpos : 0 < a)
    (hi : i+2 ≤ 12*m) (hn : ¬Affected m a i) :
    corrected m a i = target m i := by
  unfold corrected target
  apply decide_eq_decide.mpr
  unfold Affected at hn
  by_cases h : i%2=0
  · simp only [repair, expo, if_pos h, if_pos (show (i+1)%2=1 by omega),
      if_neg (show ¬(i+2)%2=1 by omega), if_neg (show ¬(i+1)%2=0 by omega)]
    split_ifs <;> unfold High Low at * <;> omega
  · simp only [repair, expo, if_neg h, if_neg (show ¬(i+1)%2=1 by omega),
      if_pos (show (i+2)%2=1 by omega), if_pos (show (i+1)%2=0 by omega)]
    split_ifs <;> unfold High Low at * <;> omega

theorem affected_unique {k r s i : ℕ} (hr : r ≤ k) (hs : s ≤ k)
    (h : Affected (11*(k+2)) (5+11*r) i) (h' : Affected (11*(k+2)) (5+11*s) i) :
    r = s := by
  unfold Affected at *
  omega

/-- Pigeonhole argument on arbitrary subsets, with no locality restriction. -/
theorem spare_correction {k : ℕ} {S : Finset ℕ} (h : S.card ≤ k) :
    ∃ r ≤ k, ∀ i ∈ S, ¬Affected (11*(k+2)) (5+11*r) i := by
  classical
  by_contra! hn
  have hex : ∀ r : ℕ, ∃ i, r ≤ k → i ∈ S ∧ Affected (11*(k+2)) (5+11*r) i := by
    intro r
    by_cases hr : r ≤ k
    · obtain ⟨i,hi⟩ := hn r hr
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun hr' => (hr hr').elim⟩
  choose f hf using hex
  have hc : (Finset.range (k+1)).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn f
    · intro r hr
      exact (hf r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).1
    · intro r hr s hs he
      have hr' := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hs' := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
      apply affected_unique hr' hs' (hf r hr').2
      rw [he]
      exact (hf s hs').2
  rw [Finset.card_range] at hc
  omega

assert_kernel_only expo_adjacent
assert_kernel_only repair_window
assert_kernel_only repair_adjacent
assert_kernel_only unchanged
assert_kernel_only spare_correction

end TetraStereo.Combinatorics.HexagonStrip
