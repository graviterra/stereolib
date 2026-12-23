import TetraStereo.Engine.RingRotorSplitAffinityFinite
import TetraStereo.Engine.RingRotorSplitPoissonCheck

/-! # Simple symmetric walks stopped on first exit from an integer interval -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

/-- Read all n fair signs. An exit must happen exactly at step n.
The terminal position is represented by the payoff evaluated there. -/
def read (N : ℕ) (g : ℕ → ℝ) : (n : ℕ) → ℕ → (Fin n → Bool) → ℝ
  | 0, i, _ => if i = 0 ∨ i = N then g i else 0
  | n+1, i, w => if 0 < i ∧ i < N then
      read N g n (if w 0 then i+1 else i-1) (fun j => w j.succ) else 0

def mass (N : ℕ) (g : ℕ → ℝ) (i n : ℕ) :=
  (∑ w : Fin n → Bool, read N g n i w) / 2^n

def anyExit (_ : ℕ) : ℝ := 1
def rightExit (N i : ℕ) : ℝ := if i = N then 1 else 0

theorem initial (N : ℕ) (g : ℕ → ℝ) (i : ℕ) :
    mass N g i 0 = if i = 0 ∨ i = N then g i else 0 := by
  simp [mass,read]

theorem stopped {i : ℕ} (h : i = 0 ∨ i = N) (g : ℕ → ℝ) (n : ℕ) :
    mass N g i (n+1) = 0 := by
  have hn : ¬(0 < i ∧ i < N) := by omega
  simp [mass,read,hn]

theorem first_step (g : ℕ → ℝ) (hi : i+2 ≤ N) (n : ℕ) :
    mass N g (i+1) (n+1) = (mass N g (i+2) n + mass N g i n)/2 := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n+1) → Bool) := Fin.consEquiv (fun _ => Bool)
  have hf (p : Bool × (Fin n → Bool)) :
      read N g (n+1) (i+1) (e p) = read N g n (if p.1 then i+2 else i) p.2 := by
    have hk : 0 < i+1 ∧ i+1 < N := by omega
    simp [read,hk,e,Fin.consEquiv]
  unfold mass
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [hf,Fintype.sum_bool,Bool.false_eq_true,↓reduceIte,pow_succ]
  ring

theorem mass_nonnegative {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) (N i n : ℕ) :
    0 ≤ mass N g i n := by
  have h (k n : ℕ) (w : Fin n → Bool) : 0 ≤ read N g n k w := by
    induction n generalizing k with
    | zero => rw [read]; split <;> simp [hg]
    | succ n ih => rw [read]; split; exact ih _ _; exact le_rfl
  exact div_nonneg (Finset.sum_nonneg fun w _ => h i n w) (by positivity)

assert_kernel_only first_step
assert_kernel_only mass_nonnegative
end TetraStereo.Engine.RingSaddle.Lattice.Walk
