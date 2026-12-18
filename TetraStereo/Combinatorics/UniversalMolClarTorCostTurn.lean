import TetraStereo.Combinatorics.UniversalMolClarTorCostReal
import TetraStereo.Combinatorics.UniversalMolClarRanksLogical

/-! # Exchange the two transverse logical directions

A unitary exchanges X and Y, and negates Z. Its action on tables
is a linear involution preserving every complex rank bound. Real
parts will always be taken in the *original* coordinate basis.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Ranks
variable {J : Type*} [Fintype J] {i h : ℕ}

def exchangeXY : Letter → Letter
  | X => Y
  | Y => X
  | a => a

def orientation (a : Letter) : ℝ := if a = Z then -1 else 1

def gate : Obs Bool := fun j k => if j = k then 0 else if j then 1 else Complex.I

theorem exchange_pauli (a : Letter) :
    pull gate (pauli a) = scaled (orientation a) (pauli (exchangeXY a)) := by
  funext j k
  cases a <;> cases j <;> cases k <;>
    norm_num [gate,pull,form,exchangeXY,scaled,orientation,pauli,entry,sign,Complex.I_mul_I] <;> simp [reduceCtorEq]

def swapWord (w : Quantum.Word J) : Quantum.Word J := exchangeXY ∘ w
def turn (T : Table J) : Table J := fun w => (∏ j, orientation (w j)) * T (swapWord w)

omit [Fintype J] in
theorem swap_twice (w : Quantum.Word J) : swapWord (swapWord w) = w := by
  funext j
  simp only [swapWord,Function.comp_apply]
  cases w j <;> rfl

theorem turn_twice (T : Table J) : turn (turn T) = T := by
  funext w
  rw [turn,turn,swap_twice,← mul_assoc,← prod_mul_distrib]
  have e (j) : orientation (w j) * orientation (swapWord w j) = 1 := by
    simp only [swapWord,Function.comp_apply]
    cases w j <;> simp [orientation,exchangeXY]
  simp [e]

theorem turn_injective : Function.Injective (turn (J := J)) :=
  Function.LeftInverse.injective turn_twice

theorem turn_add (T U : Table J) : turn (T+U) = turn T + turn U := by
  funext w
  simp [turn,mul_add]

theorem turn_encode [DecidableEq J] (A : Ens (Spin J) i) :
    table (encode (power J gate) A) = turn (table A) := by
  funext w
  apply Complex.ofReal_injective
  rw [moments,turn,Complex.ofReal_mul,Complex.ofReal_prod,moments,compress]
  simp only [power,matrix,Function.comp_def,pull_tens,exchange_pauli,swapWord]
  rw [tens_scaled]
  exact pair_scaled _ _ _

theorem turn_rank [DecidableEq J] {T : Table J} (r : RankBound T i) : RankBound (turn T) i := by
  obtain ⟨A,rfl⟩ := (Quantum.rank_iff _).mp r
  rw [← turn_encode]
  exact ensemble_rank _

theorem swapped_cost (w : Quantum.Word (Fin h)) :
    totalSpins (swapWord w) ≤ 3*h+(yset w).card := by
  have e : 3*h = ∑ _ : Fin h, 3 := by simp [mul_comm]
  rw [e,yset,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [swapWord,Function.comp_apply]
  cases w j <;> decide

theorem spin_parity (w : Quantum.Word (Fin h)) : Even (totalSpins w) ↔ Even (yset w).card := by
  have e : totalSpins w = (yset w).card + 2 * ∑ j, spins (w j) / 2 := by
    rw [yset,card_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    cases w j <;> decide
  rw [e,Nat.even_add]
  simp

assert_kernel_only turn_rank
assert_kernel_only swapped_cost
assert_kernel_only spin_parity
end
end TetraStereo.Clar.TorCost
