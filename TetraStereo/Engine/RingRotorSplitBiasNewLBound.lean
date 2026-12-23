import TetraStereo.Engine.RingRotorSplitBiasNewLPartial

/-! # Finite first and second moments without a tail assumption -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

def budget (N i : ℕ) := (i:ℝ)*(N-i)

theorem budget_nonneg (hi : i ≤ N) : 0 ≤ budget N i :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hi))

theorem budget_bound (hi : i ≤ N) : budget N i ≤ (N:ℝ)^2 := by
  unfold budget
  have h : (i:ℝ) ≤ N := by exact_mod_cast hi
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).trans (by rw [sq]; gcongr)

theorem budget_average (N i : ℕ) :
    budget N (i+2) + budget N i + 2 = 2*budget N (i+1) := by
  unfold budget
  push_cast
  ring

theorem partial_bound {g : ℕ → ℝ} (hg : ∀ j, g j ≤ 1) (hi : i ≤ N) (n : ℕ) :
    partialMoment N g i 0 n ≤ 1 ∧
    partialMoment N g i 1 n ≤ budget N i ∧
    partialMoment N g i 2 n ≤ (2*(N:ℝ)^2+1) * budget N i := by
  have hu (j) (h : j ≤ N) : 0 ≤ (2*(N:ℝ)^2+1)*budget N j :=
    mul_nonneg (by positivity) (budget_nonneg h)
  induction n generalizing i with
  | zero =>
    simp only [partialMoment,Finset.range_zero,Finset.sum_empty]
    exact ⟨zero_le_one,budget_nonneg hi,hu _ hi⟩
  | succ n ih =>
    by_cases hb : i = 0 ∨ i = N
    · simp only [boundary hb,zero_pow (by decide : 1 ≠ 0),zero_pow (by decide : 2 ≠ 0),
        pow_zero,one_mul,zero_mul]
      exact ⟨hg i,budget_nonneg hi,hu _ hi⟩
    cases i with
    | zero => exact (hb (.inl rfl)).elim
    | succ i =>
      have h : i+2 ≤ N := by omega
      obtain ⟨a,b,c⟩ := ih (by omega : i ≤ N)
      obtain ⟨a',b',c'⟩ := ih h
      have h₀ : partialMoment N g (i+1) 0 (n+1) ≤ 1 := by
        linarith only [a,a',rec_zero h g n]
      refine ⟨h₀,?_,?_⟩
      · linarith only [b,b',h₀,rec_one h g n,budget_average N i]
      · have he := congrArg (fun z : ℝ => (2*(N:ℝ)^2+1)*z) (budget_average N i)
        linarith only [he,c,c',rec_two h g n,h₀,b.trans (budget_bound (by omega)),
          b'.trans (budget_bound h)]

def moment (N : ℕ) (g : ℕ → ℝ) (i k : ℕ) :=
  ∑' n : ℕ, (n:ℝ)^k*mass N g i n

theorem summable_moment {g : ℕ → ℝ} (hg : ∀ j, g j ∈ Icc (0:ℝ) 1)
    (hi : i ≤ N) {k : ℕ} (hk : k ≤ 2) :
    Summable (fun n : ℕ => (n:ℝ)^k*mass N g i n) := by
  have h (n) := partial_bound (fun j => (hg j).2) hi n
  have h₀ (k n : ℕ) : 0 ≤ (n:ℝ)^k*mass N g i n :=
    mul_nonneg (by positivity) (mass_nonnegative (fun j => (hg j).1) _ _ _)
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl|rfl|rfl
  · exact summable_of_sum_range_le (h₀ _) (fun n => (h n).1)
  · exact summable_of_sum_range_le (h₀ _) (fun n => (h n).2.1)
  · exact summable_of_sum_range_le (h₀ _) (fun n => (h n).2.2)

assert_kernel_only partial_bound
assert_kernel_only summable_moment
end TetraStereo.Engine.RingSaddle.Lattice.Walk
