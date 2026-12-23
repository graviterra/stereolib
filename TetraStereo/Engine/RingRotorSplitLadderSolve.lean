import TetraStereo.Engine.RingRotorSplitLadderPositive
import TetraStereo.Engine.RingRotorSplitBridge

/-! # Exact Schur recursion, valid at every positive observation variance -/
set_option autoImplicit false
noncomputable section
open Real Matrix
open scoped RealInnerProductSpace
namespace TetraStereo.Engine.RingSaddle.Spectral.Ladder
variable {n : ℕ}

def derivative (a r : ℝ) (u : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (r+a) (fun i => a*u i)
def solve (a r e X : ℝ) (q u : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons ((r+a+r*X)/(1+e+e*X))
    (fun i => ((e*a-r)/(1+e+e*X)) * (u i / (q i+e)))

variable {q u : Fin n → ℝ} {e : ℝ}

theorem pair_solve (a r e X b c : ℝ) (q u : Fin n → ℝ) :
    (Fin.cons b (fun i => c*u i) : Fin (n+1) → ℝ) ⬝ᵥ solve a r e X q u =
      b*((r+a+r*X)/(1+e+e*X)) + c*((e*a-r)/(1+e+e*X))*value q u e := by
  rw [dotProduct,Fin.sum_univ_succ]
  simp only [solve,Fin.cons_zero,Fin.cons_succ,value,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem information (a r e : ℝ) (q u : Fin n → ℝ) :
    derivative a r u ⬝ᵥ solve a r e (value q u e) q u = Bridge.step a e r (value q u e) := by
  rw [derivative,pair_solve,Bridge.step]
  ring

theorem solve_eq (hp : ∀ i, 0 < q i) (he : 0 < e) (a r : ℝ) (u : Fin n → ℝ) :
    let w := solve a r e (value q u e) q u
    extend q u *ᵥ w + e • w = derivative a r u := by
  let X := value q u e
  have hX : 0 ≤ X := Finset.sum_nonneg fun i _ =>
    div_nonneg (sq_nonneg _) (add_pos (hp i) he).le
  let w := solve a r e X q u
  have hl : link u ⬝ᵥ w = ((r+a+r*X)/(1+e+e*X)) + ((e*a-r)/(1+e+e*X))*X := by
    simpa only [one_mul,link] using pair_solve a r e X 1 1 q u
  have hD : 0 < 1+e+e*X := by positivity
  change extend q u *ᵥ w + e • w = _
  ext i
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,apply_extend,hl]
  cases i using Fin.cases with
  | zero =>
    simp only [w,solve,derivative,link,Fin.cons_zero]
    field_simp
    ring
  | succ i =>
    have hq := add_pos (hp i) he
    simp only [w,solve,derivative,link,Fin.cons_succ]
    field_simp
    ring

assert_kernel_only solve_eq
assert_kernel_only information
end TetraStereo.Engine.RingSaddle.Spectral.Ladder
