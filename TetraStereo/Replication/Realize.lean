import TetraStereo.Replication.Amplify
import TetraStereo.Replication.Ranking
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Every finite convex geometry arises from independent composition

The primitive scores are natural numbers in additive units. Exponentiation
gives positive multiplicative scores. The construction realizes the same
closure at one slot and over all words, including the empty word.
-/
namespace Replication
open Finset

variable {X I : Type*}

def weight (f : I → X → ℕ) : List I → X → ℕ
  | [], _ => 0
  | i :: w, x => f i x + weight f w x

def score (f : I → X → ℕ) (w : List I) (x : X) : ℝ := 2 ^ weight f w x

lemma score_append (f : I → X → ℕ) (w v : List I) (x : X) :
    score f (w ++ v) x = score f w x * score f v x := by
  have join : weight f (w ++ v) x = weight f w x + weight f v x := by
    induction w with
    | nil => simp [weight]
    | cons i w ih => simp [weight, ih, add_assoc]
  unfold score
  rw [join, pow_add]

lemma word_bound {f : I → X → ℕ} {A : Finset X} {z : X}
    (bound : ∀ i, A.card * f i z ≤ ∑ y ∈ A, f i y) (w : List I) :
    A.card * weight f w z ≤ ∑ y ∈ A, weight f w y := by
  induction w with
  | nil => simp [weight]
  | cons i w ih =>
    simp only [weight, Nat.mul_add, sum_add_distrib]
    exact Nat.add_le_add (bound i) ih

lemma average_hides {f : I → X → ℕ} {A : Finset X} {z : X} (hn : A.Nonempty)
    (bound : ∀ i, A.card * f i z ≤ ∑ y ∈ A, f i y) : Hidden (score f) A z := by
  intro w
  by_contra lose
  have small (y) (hy : y ∈ A) : weight f w y < weight f w z := by
    apply lt_of_not_ge
    exact fun h => lose ⟨y, hy, pow_le_pow_right₀ one_le_two h⟩
  have total : ∑ y ∈ A, weight f w y < ∑ _y ∈ A, weight f w z :=
    sum_lt_sum_of_nonempty hn small
  rw [sum_const_nat (f := fun _ : X => weight f w z) (m := weight f w z) (fun _ _ => rfl)] at total
  exact (not_lt_of_ge (word_bound bound w)) total

variable [DecidableEq X] [Fintype X] {c : ClosureOperator (Finset X)}

/-- Both primitive observations and the full set of composite observations
recover exactly the specified closure. -/
theorem integral_realization (ae : AntiExchange c) (h0 : c ∅ = ∅) :
    ∃ f : Finset X → X → ℕ, Realizes (score f) c ∧
      Realizes (fun i => score f [i]) c ∧
      ∀ i x, f i x ≤ (Fintype.card X + 1) ^ Fintype.card X := by
  let r := fun B => Classical.choose (compatible_rank ae h0 B)
  have ranks (B : Finset X) := Classical.choose_spec (compatible_rank ae h0 B)
  let M := Fintype.card X + 1
  have hm : 1 ≤ M := Nat.succ_pos _
  let f := fun (i : Finset X) (x : X) => M ^ r i x
  have inside (A : Finset X) (z) (hz : z ∈ c A) : Hidden (score f) A z := by
    by_cases hin : z ∈ A
    · exact fun _ => ⟨z, hin, le_rfl⟩
    have hn : A.Nonempty := by
      rcases A.eq_empty_or_nonempty with e | n
      · rw [e, h0] at hz
        exact False.elim (notMem_empty _ hz)
      exact n
    apply average_hides hn
    intro i
    obtain ⟨y, hy, hi⟩ := (ranks i).2.2 A z hz hin
    calc
      A.card * f i z ≤ M * f i z := Nat.mul_le_mul_right _ ((card_le_univ A).trans (Nat.le_succ _))
      _ = M ^ (r i z + 1) := (pow_succ' M (r i z)).symm
      _ ≤ f i y := pow_le_pow_right₀ hm hi
      _ ≤ ∑ a ∈ A, f i a := single_le_sum (f := f i) (fun _ _ => Nat.zero_le _) hy
  have outside (A : Finset X) (z) (hh : Hidden (fun i => score f [i]) A z) : z ∈ c A := by
    by_contra hz
    obtain ⟨a, ha, hle⟩ := hh A
    have hlt : 1 < M := Nat.succ_lt_succ (Fintype.card_pos_iff.mpr ⟨z⟩)
    have lt : f A a < f A z := (pow_lt_pow_iff_right₀ hlt).mpr
      ((ranks A).2.1 a (c.le_closure A ha) z hz)
    simp only [score, weight, Nat.add_zero] at hle
    exact (not_lt_of_ge hle) ((pow_lt_pow_iff_right₀ one_lt_two).mpr lt)
  refine ⟨f, fun A z => ⟨inside A z, fun hh => outside A z (fun i => hh [i])⟩,
    fun A z => ⟨fun hz i => inside A z hz [i], outside A z⟩, ?_⟩
  exact fun i x => pow_le_pow_right₀ hm ((ranks i).1 x).le

omit [Fintype X] in
lemma separated {s : I → X → ℝ} (ae : AntiExchange c) (h0 : c ∅ = ∅)
    (rep : Realizes s c) {x y} (h : ∀ i, s i x = s i y) : x = y := by
  apply ae (A := ∅)
  · simp [h0]
  · simp [h0]
  · exact (rep _ _).mpr (fun i => ⟨y, mem_insert_self _ _, (h i).le⟩)
  · exact (rep _ _).mpr (fun i => ⟨x, mem_insert_self _ _, (h i).ge⟩)

theorem independent_iff_antiExchange (h0 : c ∅ = ∅) :
    (∃ f : Finset X → X → ℕ, Experiment (score f) ∧ Realizes (score f) c ∧
      Realizes (fun i => score f [i]) c) ↔ AntiExchange c := by
  constructor
  · rintro ⟨_, exp, rep, _⟩
    exact composition_antiExchange exp rep
  · intro ae
    obtain ⟨f, rep, one, _⟩ := integral_realization ae h0
    refine ⟨f, ⟨⟨[]⟩, ?_, ?_, ?_⟩, rep, one⟩
    · exact fun w x => pow_nonneg zero_le_two _
    · exact fun w v => ⟨w ++ v, score_append f w v⟩
    · exact fun _ _ h => separated ae h0 rep h

#print axioms integral_realization
#print axioms independent_iff_antiExchange

end Replication
