import TetraStereo.Combinatorics.UniversalMolClarTorCostUpper

/-! # Raise a lower-bound pair by one logical X direction

The added spin correlates the two signs with the X eigenstates.
It costs four retained physical spins and two off-axis measurements.
It doubles the rank bound and preserves conjugation parity.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Ranks
variable {h d i : ℕ} {T U : Table (Fin h)}

def below (h d : ℕ) (w : Quantum.Word (Fin h)) :=
  totalSpins w < 3*h+d ∨ totalFlips w < 2*h

def Witness (h d : ℕ) :=
  ∃ T U : Table (Fin h), RankBound T (2^(d-1)) ∧ RankBound U (2^(d-1)) ∧
    T ≠ U ∧ (∀ w, below h d w → T w = U w) ∧
    reflect T = (if Even (h+d) then T else U) ∧ reflect U = (if Even (h+d) then U else T)

def headX (b : Bool) (a : Letter) :=
  if a = one then (1 : ℝ) else if a = X then sign b else 0

def affix (b : Bool) (T : Table (Fin h)) : Table (Fin (h+1)) :=
  fun w => headX b (w 0) * T (Fin.tail w)

theorem turn_affix (b : Bool) (T : Table (Fin h)) : turn (affix b T) = prepend b (turn T) := by
  funext w
  rw [turn,affix,prepend,turn,Fin.prod_univ_succ]
  have e : Fin.tail (swapWord w) = swapWord (Fin.tail w) := rfl
  have head : orientation (w 0) * headX b (swapWord w 0) = pol b (w 0) := by
    simp only [swapWord,Function.comp_apply]
    cases w 0 <;> simp [headX,pol,exchangeXY,orientation]
  rw [e,← head]
  simp only [Fin.tail]
  ring

theorem affix_rank (b : Bool) (r : RankBound T i) : RankBound (affix b T) i := by
  rw [← turn_twice (affix b T),turn_affix]
  exact turn_rank (prepend_rank (turn_rank r) b)

def raise (T U : Table (Fin h)) := affix false T + affix true U

theorem reflect_raise (T U : Table (Fin h)) :
    reflect (raise T U) = raise (reflect T) (reflect U) := by
  funext w
  simp only [reflect,raise,Pi.add_apply,affix,ycount,pow_add]
  by_cases e : w 0 = Y
  · simp [e,headX]
  rw [if_neg e]
  ring

theorem below_tail {w : Quantum.Word (Fin (h+1))} (p : below (h+1) (d+1) w) (e : w 0 = X) :
    below h d (Fin.tail w) := by
  have a : totalSpins w = 4 + totalSpins (Fin.tail w) := by
    rw [totalSpins,Fin.sum_univ_succ,e,spins]
    rfl
  have b : totalFlips w = 2 + totalFlips (Fin.tail w) := by
    rw [totalFlips,Fin.sum_univ_succ,e,flips]
    rfl
  unfold below at p ⊢
  omega

theorem Witness.grow (u : Witness h d) (p : 1 ≤ d) : Witness (h+1) (d+1) := by
  obtain ⟨T,U,a,b,n,e,v,w⟩ := u
  have size : 2^(d+1-1) = 2^(d-1) + 2^(d-1) := by
    rw [show d+1-1 = (d-1)+1 by omega,pow_succ,mul_two]
  refine ⟨raise T U,raise U T,?_,?_,?_,?_,?_,?_⟩
  · rw [size]
    exact rank_add (affix_rank _ a) (affix_rank _ b)
  · rw [size]
    exact rank_add (affix_rank _ b) (affix_rank _ a)
  · intro q
    apply n
    funext x
    have m := congrFun q (Fin.cons X x)
    simp [raise,affix,headX,sign] at m
    linarith
  · intro x q
    by_cases t : x 0 = X
    · simp [raise,affix,e _ (below_tail q t)]
    · simp [raise,affix,headX,t,add_comm]
  all_goals
    have p' : Even (h+1+(d+1)) ↔ Even (h+d) := by simp only [Nat.even_iff];omega
    simp only [reflect_raise,v,w,p']
    split <;> rfl

assert_kernel_only affix_rank
assert_kernel_only Witness.grow
end
end TetraStereo.Clar.TorCost
