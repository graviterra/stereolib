import TetraStereo.KernelOnly
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite analogue of the range-time predictor

For the symmetric walk killed at 0 or N the boundary system describes
the right-exit probability p and the first moment v weighted by that exit.
We solve the system uniquely and telescope the conditional sojourn times
along every possible list of orientation changes.
-/
noncomputable section
set_option autoImplicit false
namespace TetraStereo.Engine.RingSaddle.Lattice

theorem harmonic_zero {N : ℕ} (hn : 0 < N) {u : ℕ → ℝ} (hz : u 0 = 0) (he : u N = 0)
    (hd : ∀ k : ℕ, k+2 ≤ N → u (k+2) + u k = 2 * u (k+1)) :
    ∀ i ≤ N, u i = 0 := by
  have lin (i : ℕ) (hi : i ≤ N) : u i = i * u 1 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      match i with
      | 0 => simp [hz]
      | 1 => simp
      | k+2 =>
        have h := hd k hi
        rw [ih k (by omega) (by omega), ih (k+1) (by omega) (by omega)] at h
        push_cast at h ⊢
        linarith
  have h1 := (mul_eq_zero.mp ((lin N le_rfl).symm.trans he)).resolve_left
    (by positivity : (N : ℝ) ≠ 0)
  intro i hi
  rw [lin i hi, h1, mul_zero]

structure Exit (N : ℕ) (p v : ℕ → ℝ) : Prop where
  left : p 0 = 0
  right : p N = 1
  average : ∀ i : ℕ, i+2 ≤ N → p (i+2) + p i = 2*p (i+1)
  zero : v 0 = 0
  terminal : v N = 0
  moment : ∀ i : ℕ, i+2 ≤ N → v (i+2) + v i + 2*p (i+1) = 2*v (i+1)

theorem solution {N : ℕ} (hn : 0 < N) {p v : ℕ → ℝ} (h : Exit N p v) :
    ∀ i ≤ N, p i = i / (N:ℝ) ∧ v i = p i * ((N:ℝ)^2 - (i:ℝ)^2)/3 := by
  have ha : (N:ℝ) ≠ 0 := by positivity
  have hp (i : ℕ) (hi : i ≤ N) : p i = i / (N:ℝ) := by
    apply sub_eq_zero.mp
    refine harmonic_zero hn (u := fun j => p j - j / (N:ℝ)) (by simp [h.left])
      (by simp [h.right,ha]) ?_ i hi
    intro k hk
    push_cast
    simp only [div_eq_mul_inv]
    linarith [h.average k hk]
  intro i hi
  refine ⟨hp i hi, sub_eq_zero.mp ?_⟩
  refine harmonic_zero hn (u := fun j => v j - p j * ((N:ℝ)^2 - (j:ℝ)^2)/3)
    (by simp [h.zero,h.left]) (by simp [h.terminal]) ?_ i hi
  intro k hk
  have hm := h.moment k hk
  rw [hp (k+1) (by omega)] at hm
  dsimp only
  rw [hp (k+2) hk, hp k (by omega), hp (k+1) (by omega)]
  push_cast at hm ⊢
  field_simp at hm ⊢
  linarith

def unitTime (j : ℕ) : ℝ := (((j:ℝ)+1)^2-1)/3

/-- The next extension of a range j exits an interval of length j+2.
Using i=1 gives an orientation change. Reflection allows i=j+1 for a stay. -/
theorem extension {j : ℕ} {p v : ℕ → ℝ} (h : Exit (j+2) p v) (flip : Bool) :
    let i := if flip then 1 else j+1
    0 < p i ∧ v i / p i = unitTime (j+1) - unitTime j + (if flip then unitTime j else 0) := by
  let i := if flip then 1 else j+1
  have hi : 0 < i := by unfold i; split <;> omega
  obtain ⟨hp,hv⟩ := solution (by omega) h i (by unfold i; split <;> omega)
  have hp' : 0 < p i := hp.symm ▸ (by positivity : 0 < (i:ℝ)/↑(j+2))
  refine ⟨hp', ?_⟩
  change v i / p i = _
  rw [hv, div_right_comm, mul_div_cancel_left₀ _ hp'.ne']
  unfold unitTime i
  cases flip <;> norm_num <;> ring

def clock (j : ℕ) : List Bool → ℝ
  | [] => 0
  | b :: rest => (unitTime (j+1) - unitTime j + if b then unitTime j else 0) +
      clock (j+1) rest

def signal (j : ℕ) : List Bool → ℝ
  | [] => 0
  | b :: rest => (if b then unitTime j else 0) + signal (j+1) rest

theorem telescope (j : ℕ) (bs : List Bool) :
    clock j bs = unitTime (j+bs.length) - unitTime j + signal j bs := by
  induction bs generalizing j with
  | nil => simp [clock, signal]
  | cons b bs ih =>
    rw [clock, signal, ih, List.length_cons, show j+1+bs.length = j+(bs.length+1) by omega]
    ring

theorem both_times (bs : List Bool) :
    1 + clock 1 bs = unitTime (1+bs.length) + signal 1 bs := by
  rw [telescope, show unitTime 1 = 1 by norm_num [unitTime]]
  ring

assert_kernel_only solution
assert_kernel_only extension
assert_kernel_only both_times
end TetraStereo.Engine.RingSaddle.Lattice
end
