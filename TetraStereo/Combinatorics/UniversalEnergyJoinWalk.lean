import TetraStereo.Combinatorics.UniversalEnergyStepsMeter
import TetraStereo.Combinatorics.UniversalMeterJoin

/-!
# Sparse packing and reachability decisions

The top-level conjunction tree includes the domain, auxiliary gate
equations, threshold tests, endpoint equalities and distance tests.
Flatten it before projecting. Direct assignments can then be used by
the sparse solver. A disjunction or negation is a single factor, as
splitting beneath it could change satisfiability.

A right-to-left accumulator emits each factor once in its original
order. True leaves are discarded. The meter then uses the existing
complete row-name list and charges each sparse elimination step.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open HexagonCage.Runtime Work

variable {α : Type}

def factorsOnto : Formula α → List (Formula α) → List (Formula α)
  | .and f g, tail => factorsOnto f (factorsOnto g tail)
  | .top, tail => tail
  | f, tail => f::tail

theorem factorsOnto_iff (f : Formula α) (tail : List (Formula α)) (ρ : α → ℝ) :
    (∀ g ∈ factorsOnto f tail, g.Holds ρ) ↔ f.Holds ρ ∧ ∀ g ∈ tail, g.Holds ρ := by
  induction f generalizing tail with
  | and f g l r => rw [factorsOnto,l,r,Formula.Holds,and_assoc]
  | _ => simp [factorsOnto]

def factorsM : Formula α → List (Formula α) → Meter (List (Formula α))
  | .and f g, tail => (factorsM g tail).next (factorsM f)
  | .top, tail => unitOp tail
  | f, tail => unitOp (f::tail)

def factorCost : Formula α → ℕ
  | .and f g => factorCost g + factorCost f + 1
  | _ => 1

@[simp] theorem factorsM_out (f : Formula α) (tail : List (Formula α)) :
    (factorsM f tail).out = factorsOnto f tail := by
  induction f generalizing tail <;> simp_all only [factorsM,factorsOnto,Meter.next,unitOp]

theorem factorsM_steps (f : Formula α) (tail : List (Formula α)) :
    (factorsM f tail).steps = factorCost f := by
  induction f generalizing tail <;> simp_all only [factorsM,factorCost,Meter.next,unitOp]

theorem factorCost_le (f : Formula α) : factorCost f ≤ formulaNodes f := by
  induction f <;> simp only [factorCost,formulaNodes] <;> omega

section Solve
variable [DecidableEq α] (xs : List α) (f : Formula α)

def solveJoinM := (factorsM f []).next (Work.solveM xs)

def solveJoinCost := factorCost f + Work.solveCost xs (factorsOnto f []) + 1

theorem solveJoinM_out (full : ∀ i, i ∈ xs) : (solveJoinM xs f).out = decideSat xs f := by
  have h : Join.scope (factorsOnto f []) ⊆ xs := fun j _ => full j
  rw [Bool.eq_iff_iff,solveJoinM,Meter.next]
  simp only [factorsM_out,Work.solveM_out,Join.solve_iff _ _ h,decideSat_iff xs f full,
    factorsOnto_iff,Formula.Sat,List.not_mem_nil,false_implies,implies_true,and_true]

theorem solveJoinM_steps : (solveJoinM xs f).steps = solveJoinCost xs f := by
  simp only [solveJoinM,Meter.next,factorsM_steps,factorsM_out,Work.solveM_steps,solveJoinCost]
end Solve

variable [DecidableEq α] (D : Formula α) (p : Potential α) (a : ℚ) (xs : List α)
  (ε : ℚ) (x y : α → ℚ)

def packJoinM (n : ℕ) : Meter Bool :=
  ((rowNamesM p xs n).both ((framesM D p a n).both (apartM p xs ε n) Formula.and) Prod.mk).next
    fun z => solveJoinM z.1 z.2

def packJoinCost (n : ℕ) :=
  rowNamesCost p xs n + (framesCost D p a n + apartCost xs n + 1) + 1 +
    solveJoinCost (rowNames p xs n) ((frames D p a n).and (apart p xs ε n)) + 1

theorem packJoinM_out (full : ∀ i, i ∈ xs) (n : ℕ) :
    (packJoinM D p a xs ε n).out = pack D p a xs ε n := by
  simp only [packJoinM,Meter.next,Meter.both,rowNamesM_out,framesM_out,apartM_out,pack]
  exact solveJoinM_out _ _ (rowNames_full p xs full n)

theorem packJoinM_steps (n : ℕ) :
    (packJoinM D p a xs ε n).steps = packJoinCost D p a xs ε n := by
  simp only [packJoinM,Meter.next,Meter.both,rowNamesM_steps,framesM_steps,apartM_steps,
    rowNamesM_out,framesM_out,apartM_out,solveJoinM_steps,packJoinCost]

def reachJoinM (n : ℕ) : Meter Bool :=
  ((rowNamesM p xs (n+1)).both
    ((framesM D p a (n+1)).both (walkM p xs ε x y n) Formula.and) Prod.mk).next
      fun z => solveJoinM z.1 z.2

def reachJoinCost (n : ℕ) :=
  rowNamesCost p xs (n+1) + (framesCost D p a (n+1) + walkCost xs n + 1) + 1 +
    solveJoinCost (rowNames p xs (n+1)) ((frames D p a (n+1)).and (walk p xs ε x y n)) + 1

theorem reachJoinM_out (full : ∀ i, i ∈ xs) (n : ℕ) :
    (reachJoinM D p a xs ε x y n).out = reach D p a xs ε x y n := by
  simp only [reachJoinM,Meter.next,Meter.both,rowNamesM_out,framesM_out,walkM_out,reach]
  exact solveJoinM_out _ _ (rowNames_full p xs full (n+1))

theorem reachJoinM_steps (n : ℕ) :
    (reachJoinM D p a xs ε x y n).steps = reachJoinCost D p a xs ε x y n := by
  simp only [reachJoinM,Meter.next,Meter.both,rowNamesM_steps,framesM_steps,walkM_steps,
    rowNamesM_out,framesM_out,walkM_out,solveJoinM_steps,reachJoinCost]

assert_kernel_only factorsOnto_iff
assert_kernel_only factorsM_out
assert_kernel_only factorsM_steps
assert_kernel_only factorCost_le
assert_kernel_only solveJoinM_out
assert_kernel_only solveJoinM_steps
assert_kernel_only packJoinM_out
assert_kernel_only packJoinM_steps
assert_kernel_only reachJoinM_out
assert_kernel_only reachJoinM_steps

end TetraStereo.Combinatorics.Universal.Energy
