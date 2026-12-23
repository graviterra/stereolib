import TetraStereo.Engine.RingRotorSplitBiasNewLSystem

/-! # Normalization, exit probabilities and extension moments for the fair walk -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

theorem any_payoff (i : ℕ) : anyExit i ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩

theorem right_payoff (N i : ℕ) : rightExit N i ∈ Icc (0:ℝ) 1 := by
  unfold rightExit
  split <;> simp

theorem total (hn : 0 < N) (hi : i ≤ N) : moment N anyExit i 0 = 1 := by
  apply sub_eq_zero.mp
  refine harmonic_zero hn (u := fun j => moment N anyExit j 0 - 1) ?_ ?_ ?_ i hi
  · dsimp only; rw [edge (Or.inl rfl)]; simp [anyExit]
  · dsimp only; rw [edge (Or.inr rfl)]; simp [anyExit]
  intro k hk
  dsimp only
  linarith [harmonic_mass any_payoff hk]

theorem duration (hn : 0 < N) :
    Duration N (fun i => moment N anyExit i 1) (fun i => moment N anyExit i 2) where
  left := by rw [edge (Or.inl rfl)]; simp
  right := by rw [edge (Or.inr rfl)]; simp
  zero := by rw [edge (Or.inl rfl)]; simp
  terminal := by rw [edge (Or.inr rfl)]; simp
  average := by
    intro i hi
    have h := linear_mass any_payoff hi
    rw [total hn (by omega : i+1 ≤ N),mul_one] at h
    exact h
  second := by
    intro i hi
    have h := linear_mass any_payoff hi
    have h' := quadratic_mass any_payoff hi
    rw [total hn (by omega : i+1 ≤ N)] at h h'
    linarith only [h,h']

theorem exit (hn : 0 < N) :
    Exit N (fun i => moment N (rightExit N) i 0) (fun i => moment N (rightExit N) i 1) where
  left := by rw [edge (Or.inl rfl)]; simp [rightExit,hn.ne]
  right := by rw [edge (Or.inr rfl)]; simp [rightExit]
  zero := by rw [edge (Or.inl rfl)]; simp
  terminal := by rw [edge (Or.inr rfl)]; simp
  average := fun _ hi => harmonic_mass (right_payoff N) hi
  moment := fun _ hi => linear_mass (right_payoff N) hi

theorem delay (j : ℕ) (flip : Bool) :
    let i := if flip then 1 else j+1
    0 < moment (j+2) (rightExit (j+2)) i 0 ∧
    moment (j+2) (rightExit (j+2)) i 1 / moment (j+2) (rightExit (j+2)) i 0 =
      unitTime (j+1) - unitTime j + (if flip then unitTime j else 0) :=
  extension (exit (show 0 < j+2 by omega)) flip

theorem statistics (j : ℕ) :
    moment (j+2) (rightExit (j+2)) 1 0 = 1/((j:ℝ)+2) ∧
    moment (j+2) anyExit 1 1 = j+1 ∧
    moment (j+2) anyExit 1 2 = ((j:ℝ)+1)*(((j:ℝ)+2)^2-2+(j+1))/3 := by
  have hn : 0 < j+2 := by omega
  have hp := (solution hn (exit hn) 1 hn).1
  obtain ⟨h₁,h₂⟩ := (duration hn).solve hn 1 hn
  push_cast at hp h₁ h₂
  refine ⟨hp,by linarith,?_⟩
  rw [h₂,h₁]
  ring

assert_kernel_only total
assert_kernel_only duration
assert_kernel_only exit
assert_kernel_only statistics
assert_kernel_only delay
end TetraStereo.Engine.RingSaddle.Lattice.Walk
