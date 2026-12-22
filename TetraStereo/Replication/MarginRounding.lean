import TetraStereo.Replication.MarginPotential
import Mathlib.Data.Real.Sqrt

/-!
# Choosing rounding directions and correcting the total

The correction restores the exact count using zero or one increment above
each floor. It can increment a coordinate with zero remainder.
-/

noncomputable section
namespace Replication.Margin
open Finset Real
variable {ι β : Type*} [Fintype ι] [Nonempty ι]

private def gap (a : ℝ) (b : ι → β → ℝ) (r : β → ℝ) (s A : Finset β) (i : ι) : ℝ :=
  2*a*((∑ j ∈ A, b i j) - ∑ j ∈ s, b i j * r j)

private lemma choose_set {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k)
    (b : ι → β → ℝ) (hb : ∀ i j, |b i j| ≤ 1)
    (r : β → ℝ) (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j < 1) (s : Finset β) :
    ∃ A ⊆ s, potential (gap a b r s A) + k*((A.card : ℝ) - ∑ j ∈ s, r j)^2 ≤
      log (Fintype.card ι) + (s.card : ℝ)*(log (cosh a) + k/4) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨∅, Subset.rfl, by simp [potential, gap]⟩
  | @insert j s hj ih =>
    obtain ⟨A, hA, hcost⟩ := ih
    have hja : j ∉ A := fun h => hj (hA h)
    let t := (A.card : ℝ) - ∑ u ∈ s, r u
    obtain ⟨c, hc, hstep⟩ := choose_step ha hk (hr j) (hr' j) (gap a b r s A)
      (fun i => b i j) (fun i => hb i j) t
    obtain ⟨B, hB, he, hcount⟩ : ∃ B ⊆ insert j s,
        gap a b r (insert j s) B =
          (fun i => gap a b r s A i + 2*a*b i j*((c : ℝ)-r j)) ∧
        (B.card : ℝ) - ∑ u ∈ insert j s, r u = t + ((c : ℝ)-r j) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h|h
      · subst c
        refine ⟨A, hA.trans (subset_insert _ _), ?_, ?_⟩
        · funext i
          simp only [gap, sum_insert hj, Nat.cast_zero]
          ring
        · simp only [t, sum_insert hj, Nat.cast_zero]
          ring
      · subst c
        refine ⟨insert j A, insert_subset_insert j hA, ?_, ?_⟩
        · funext i
          simp only [gap, sum_insert hj, sum_insert hja, Nat.cast_one]
          ring
        · simp only [t, sum_insert hj, card_insert_of_notMem hja, Nat.cast_add, Nat.cast_one]
          ring
    refine ⟨B, hB, ?_⟩
    rw [he, hcount, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    apply hstep.trans
    unfold t
    linarith only [hcost]

private lemma correct_up (w : β → ℝ) (hw : ∀ j, |w j| ≤ 1)
    {A B : Finset β} (hAB : A ⊆ B) :
    (∑ j ∈ B, w j) - ∑ j ∈ A, w j ≤ (B.card : ℝ) - A.card := by
  have h := sum_le_sum_of_subset_of_nonneg (f := fun j => 1 - w j) hAB
    (fun j _ _ => sub_nonneg.mpr (le_trans (le_abs_self _) (hw j)))
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h
  linarith

private lemma correct (w : β → ℝ) (hw : ∀ j, |w j| ≤ 1)
    {A B : Finset β} (hAB : A ⊆ B ∨ B ⊆ A) :
    (∑ j ∈ B, w j) - ∑ j ∈ A, w j ≤ |(A.card : ℝ) - B.card| := by
  rcases hAB with h|h
  · rw [abs_sub_comm]
    exact (correct_up w hw h).trans (le_abs_self _)
  have hc := correct_up (fun j => -w j) (by simpa) h
  simp only [sum_neg_distrib] at hc
  exact le_trans (by linarith only [hc] : _ ≤ (A.card : ℝ) - B.card) (le_abs_self _)

variable [Fintype β] [Nonempty β]

private lemma square_cost {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (t : ℝ) :
    2*a*|t| + d*(2*a/√d)/4 ≤ (2*a/√d)*t^2 + a*√d := by
  have hp := Real.sqrt_pos.mpr hd
  field_simp
  nlinarith [sq_nonneg (2*|t| - √d), Real.sq_sqrt hd.le, sq_abs t]

/-- A single set of prescribed size controls every row at once. -/
theorem balanced_subset {a : ℝ} (ha : 0 < a)
    (b : ι → β → ℝ) (hb : ∀ i j, |b i j| ≤ 1)
    (r : β → ℝ) (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j < 1)
    (u : ℕ) (hu : ∑ j, r j = (u : ℝ)) :
    ∃ B : Finset β, B.card = u ∧ ∀ i,
      2*a*((∑ j ∈ B, b i j) - ∑ j, b i j * r j) ≤
      log (Fintype.card ι) + Fintype.card β * log (cosh a) + a*√(Fintype.card β : ℝ) := by
  let d := (Fintype.card β : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hu' : u ≤ (univ : Finset β).card := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [← hu]
    simpa using (sum_le_sum (s := univ) (fun j _ => (hr' j).le))
  obtain ⟨A,hA,hcost⟩ := choose_set ha (show 0 ≤ 2*a/√d by positivity) b hb r hr hr' univ
  obtain ⟨B,hB,hsub⟩ : ∃ B : Finset β, B.card = u ∧ (A ⊆ B ∨ B ⊆ A) := by
    rcases le_total A.card u with h|h
    · obtain ⟨B,h₁,_,h₂⟩ := exists_subsuperset_card_eq hA h hu'
      exact ⟨B,h₂,.inl h₁⟩
    obtain ⟨B,h₁,h₂⟩ := exists_subset_card_eq h
    exact ⟨B,h₂,.inr h₁⟩
  refine ⟨B, hB, fun i => ?_⟩
  have corr := correct (b i) (hb i) hsub
  rw [hB] at corr
  have bound : gap a b r univ A i ≤ potential (gap a b r univ A) := by
    rw [potential, ← log_exp (gap a b r univ A i)]
    exact log_le_log (exp_pos _) (single_le_sum (f := fun j => exp (gap a b r univ A j))
      (fun j _ => (exp_pos _).le) (mem_univ i))
  rw [card_univ, hu] at hcost
  have tax := square_cost ha hd ((A.card : ℝ) - u)
  unfold d at *
  unfold gap at bound hcost
  linarith only [mul_le_mul_of_nonneg_left corr (show 0 ≤ 2*a by positivity), hcost, bound, tax]

#print axioms balanced_subset

end Replication.Margin
