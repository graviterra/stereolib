import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Basic
import TetraStereo.KernelOnly

/-! # Sharp adaptive and fixed costs for paired threshold readings

State k in 0 through n represents k zeros followed by n-k ones. Position
i, indexed from zero, is one exactly when k ≤ i. A query reads an ordered
pair of positions, with equal positions encoding a single reading. Its three
possible answers are 11, 01 and 00. The sharp budgets are expressed by
integer inequalities, including n = 0.
-/

namespace TetraStereo.Combinatorics.ThresholdReads

abbrev Query := ℕ × ℕ

def Valid (n : ℕ) (q : Query) : Prop := q.1 ≤ q.2 ∧ q.2 < n

inductive Tree where
  | leaf (answer : ℕ)
  | ask (q : Query) (left middle right : Tree)

def run : Tree → ℕ → ℕ
  | .leaf answer, _ => answer
  | .ask q l m r, k =>
    if k ≤ q.1 then run l k else if k ≤ q.2 then run m k else run r k

def legal (n : ℕ) : Tree → Prop
  | .leaf _ => True
  | .ask q l m r => Valid n q ∧ legal n l ∧ legal n m ∧ legal n r

def depth : Tree → ℕ
  | .leaf _ => 0
  | .ask _ l m r => max (depth l) (max (depth m) (depth r)) + 1

/-- Exact on the inclusive interval, with no obligation on an empty interval. -/
def Exact (D : Tree) (a b : ℕ) : Prop := ∀ k, a ≤ k → k ≤ b → run D k = k

/-- Each additional query increases the capacity by at most a factor of three. -/
theorem capacity (d : ℕ) (D : Tree) (a b : ℕ) (budget : depth D ≤ d)
    (correct : Exact D a b) : b + 1 ≤ a + 3 ^ d := by
  induction d generalizing D a b with
  | zero =>
    cases D with
    | leaf z =>
      by_cases h : a ≤ b
      · have ha : z = a := correct a le_rfl h
        have hb : z = b := correct b h le_rfl
        omega
      · omega
    | ask q l m r => simp [depth] at budget
  | succ d ih =>
    rw [Nat.pow_succ]
    cases D with
    | leaf z =>
      have pos : 0 < 3 ^ d := Nat.pow_pos (by decide)
      by_cases h : a ≤ b
      · have ha : z = a := correct a le_rfl h
        have hb : z = b := correct b h le_rfl
        omega
      · omega
    | ask q l m r =>
      rw [depth] at budget
      have left := ih l a (min b q.1) (by omega) (by
        intro k ha hb
        simpa only [run, if_pos (show k ≤ q.1 by omega)] using correct k ha (by omega))
      have mid := ih m (max a (q.1 + 1)) (min b q.2) (by omega) (by
        intro k ha hb
        simpa only [run, if_neg (show ¬k ≤ q.1 by omega),
          if_pos (show k ≤ q.2 by omega)] using correct k (by omega) (by omega))
      have right := ih r (max a (max (q.1 + 1) (q.2 + 1))) b (by omega) (by
        intro k ha hb
        simpa only [run, if_neg (show ¬k ≤ q.1 by omega),
          if_neg (show ¬k ≤ q.2 by omega)] using correct k (by omega) hb)
      omega

/-- Construct three consecutive blocks of capacity at most 3^d. Clamp
both positions below the last state so every query is physically available. -/
theorem interval_tree (n d a b : ℕ) (bound : b ≤ n) (room : b + 1 ≤ a + 3 ^ d) :
    ∃ D : Tree, legal n D ∧ depth D ≤ d ∧ Exact D a b := by
  induction d generalizing a b with
  | zero =>
    refine ⟨.leaf a, trivial, le_rfl, ?_⟩
    intro k ha hb
    change a = k
    omega
  | succ d ih =>
    by_cases small : b ≤ a
    · refine ⟨.leaf a, trivial, Nat.zero_le _, ?_⟩
      intro k ha hb
      change a = k
      omega
    rw [Nat.pow_succ] at room
    have pos : 0 < 3 ^ d := Nat.pow_pos (by decide)
    let i := min (a + 3 ^ d - 1) (b - 1)
    let j := min (a + 2 * 3 ^ d - 1) (b - 1)
    obtain ⟨l, hl, dl, cl⟩ := ih a i (by omega) (by omega)
    obtain ⟨m, hm, dm, cm⟩ := ih (i + 1) j (by omega) (by omega)
    obtain ⟨r, hr, dr, cr⟩ := ih (j + 1) b bound (by omega)
    refine ⟨.ask (i, j) l m r, ⟨⟨?_, ?_⟩, hl, hm, hr⟩, ?_, ?_⟩
    · change i ≤ j
      omega
    · change j < n
      omega
    · rw [depth]
      omega
    · intro k ha hb
      change (if k ≤ i then run l k else if k ≤ j then run m k else run r k) = k
      split
      · exact cl k ha (by omega)
      · split
        · exact cm k (by omega) (by omega)
        · exact cr k (by omega) hb

theorem adaptive_iff (n d : ℕ) :
    (∃ D : Tree, legal n D ∧ depth D ≤ d ∧ Exact D 0 n) ↔ n + 1 ≤ 3 ^ d := by
  constructor
  · rintro ⟨D, _, hd, hc⟩
    simpa using capacity d D 0 n hd hc
  · intro h
    exact interval_tree n d 0 n le_rfl (by simpa using h)

/-- The two queried bits agree between two states. -/
def Same (q : Query) (x y : ℕ) : Prop :=
  (x ≤ q.1 ↔ y ≤ q.1) ∧ (x ≤ q.2 ↔ y ≤ q.2)

def Fixed (n : ℕ) (s : List Query) : Prop :=
  ∀ x y, x ≤ n → y ≤ n → (∀ q ∈ s, Same q x y) → x = y

def covered : List Query → Finset ℕ
  | [] => ∅
  | q :: s => insert q.1 (insert q.2 (covered s))

theorem mem_covered (i : ℕ) (s : List Query) :
    i ∈ covered s ↔ ∃ q ∈ s, i = q.1 ∨ i = q.2 := by
  induction s with
  | nil => simp [covered]
  | cons q s ih =>
    simp only [covered, Finset.mem_insert, ih, List.mem_cons]
    constructor
    · rintro (h | h | ⟨p, hp, eq⟩)
      · exact ⟨q, Or.inl rfl, Or.inl h⟩
      · exact ⟨q, Or.inl rfl, Or.inr h⟩
      · exact ⟨p, Or.inr hp, eq⟩
    · rintro ⟨p, rfl | hp, eq⟩
      · exact eq.imp_right Or.inl
      · exact Or.inr (Or.inr ⟨p, hp, eq⟩)

/-- Adjacent states disagree only at the intervening position. -/
theorem fixed_iff_cover (n : ℕ) (s : List Query) :
    Fixed n s ↔ Finset.range n ⊆ covered s := by
  constructor
  · intro fixed i hi
    have lt := Finset.mem_range.mp hi
    by_contra miss
    have eq := fixed i (i + 1) (by omega) lt (by
      intro q hq
      have ne : ¬(i = q.1 ∨ i = q.2) :=
        fun e => miss ((mem_covered i s).mpr ⟨q, hq, e⟩)
      unfold Same
      omega)
    omega
  · intro cover x y hx hy same
    by_contra ne
    obtain ⟨q, hq, e⟩ := (mem_covered (min x y) s).mp
      (cover (Finset.mem_range.mpr (by omega)))
    have eq := same q hq
    unfold Same at eq
    omega

theorem covered_card (s : List Query) : (covered s).card ≤ 2 * s.length := by
  induction s with
  | nil => simp [covered]
  | cons q s ih =>
    have h := Finset.card_insert_le q.1 (insert q.2 (covered s))
    have k := Finset.card_insert_le q.2 (covered s)
    rw [covered, List.length_cons]
    omega

private theorem cover_exists (d n : ℕ) (h : n ≤ 2 * d) :
    ∃ s : List Query, (∀ q ∈ s, Valid n q) ∧ s.length ≤ d ∧ Finset.range n ⊆ covered s := by
  induction d generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    exact ⟨[], by simp, le_rfl, by simp [hn]⟩
  | succ d ih =>
    by_cases zero : n = 0
    · exact ⟨[], by simp, Nat.zero_le _, by simp [zero]⟩
    obtain ⟨s, valid, len, cov⟩ := ih (n - 2) (by omega)
    refine ⟨(n - 2, n - 1) :: s, ?_, Nat.succ_le_succ len, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨show n - 2 ≤ n - 1 by omega, show n - 1 < n by omega⟩
      · obtain ⟨le, lt⟩ := valid q hq
        exact ⟨le, by omega⟩
    · intro i hi
      have lt := Finset.mem_range.mp hi
      simp only [covered, Finset.mem_insert]
      by_cases small : i < n - 2
      · exact Or.inr (Or.inr (cov (Finset.mem_range.mpr small)))
      · omega

theorem fixed_iff (n d : ℕ) :
    (∃ s : List Query, (∀ q ∈ s, Valid n q) ∧ s.length ≤ d ∧ Fixed n s) ↔ n ≤ 2 * d := by
  constructor
  · rintro ⟨s, _, len, fixed⟩
    have h := Finset.card_le_card ((fixed_iff_cover n s).mp fixed)
    rw [Finset.card_range] at h
    have upper := covered_card s
    omega
  · intro h
    obtain ⟨s, valid, len, cov⟩ := cover_exists d n h
    exact ⟨s, valid, len, (fixed_iff_cover n s).mpr cov⟩

assert_kernel_only TetraStereo.Combinatorics.ThresholdReads.capacity
assert_kernel_only TetraStereo.Combinatorics.ThresholdReads.interval_tree
assert_kernel_only TetraStereo.Combinatorics.ThresholdReads.adaptive_iff
assert_kernel_only TetraStereo.Combinatorics.ThresholdReads.mem_covered
assert_kernel_only TetraStereo.Combinatorics.ThresholdReads.fixed_iff_cover
assert_kernel_only TetraStereo.Combinatorics.ThresholdReads.covered_card
assert_kernel_only TetraStereo.Combinatorics.ThresholdReads.fixed_iff

end TetraStereo.Combinatorics.ThresholdReads
