import TetraStereo.Combinatorics.UniversalEnergyMinimax
import TetraStereo.Combinatorics.UniversalEnergyHingeModel

/-!
# Rational bisection for an attained path barrier

Begin with a lower bound on the barrier and a compact upper sublevel
admitting a path between the endpoints. Every queried
sublevel lies inside it and is compact. The test includes equality,
so the upper endpoint always admits a path. Outside these hypotheses
a failed compactness check is propagated as none.

Each round charges one fixed arithmetic operation for the midpoint,
the entire cost of checking that level, and two control operations.
The final return costs one operation.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.Bisection
open HexagonCage.Runtime

abbrev Result := Option (ℚ × ℚ)
def half (l b : ℚ) := (l+b)/2

variable (test : ℚ → Meter (Option Bool))

def bracketM : ℚ → ℚ → ℕ → Meter Result
  | l,b,0 => unitOp (some (l,b))
  | l,b,n+1 => (unitOp (half l b)).next fun m => (test m).next fun
    | none => unitOp none
    | some true => bracketM l m n
    | some false => bracketM m b n

def cost (answer : ℚ → Option Bool) (work : ℚ → ℕ) : ℚ → ℚ → ℕ → ℕ
  | _,_,0 => 1
  | l,b,n+1 =>
    let m := half l b
    let rest := match answer m with
      | none => 1
      | some true => cost answer work l m n
      | some false => cost answer work m b n
    work m + rest + 3

theorem bracketM_steps (l b : ℚ) (n : ℕ) :
    (bracketM test l b n).steps =
      cost (fun t => (test t).out) (fun t => (test t).steps) l b n := by
  induction n generalizing l b with
  | zero => rfl
  | succ n ih =>
    simp only [bracketM,Meter.next,unitOp,cost]
    cases h : (test (half l b)).out with
    | none => simp only; omega
    | some j => cases j <;> simp only [ih] <;> omega

theorem bracketM_congr (other : ℚ → Meter (Option Bool))
    (eq : ∀ t, (test t).out = (other t).out) (l b : ℚ) (n : ℕ) :
    (bracketM test l b n).out = (bracketM other l b n).out := by
  induction n generalizing l b with
  | zero => rfl
  | succ n ih =>
    simp only [bracketM,Meter.next,unitOp,eq]
    cases (other (half l b)).out with
    | none => rfl
    | some j => cases j <;> exact ih _ _

theorem bracketM_spec (s : ℝ) (l b : ℚ) (n : ℕ)
    (hl : (l:ℝ) ≤ s) (hb : s ≤ b)
    (correct : ∀ t : ℚ, t ≤ b → ∃ j, (test t).out = some j ∧ (j = true ↔ s ≤ t)) :
    ∃ lo hi : ℚ, (bracketM test l b n).out = some (lo,hi) ∧
      l ≤ lo ∧ (lo:ℝ) ≤ s ∧ s ≤ hi ∧ hi ≤ b ∧ hi-lo = (b-l)/2^n := by
  induction n generalizing l b with
  | zero => exact ⟨l,b,rfl,le_rfl,hl,hb,le_rfl,by simp⟩
  | succ n ih =>
    have le : l ≤ b := by exact_mod_cast hl.trans hb
    have left : l ≤ half l b := by unfold half; linarith
    have right : half l b ≤ b := by unfold half; linarith
    obtain ⟨j,eq,cut⟩ := correct _ right
    simp only [bracketM,Meter.next,unitOp,eq]
    cases j with
    | true =>
      obtain ⟨lo,hi,hout,hlo,hs,ht,hhi,hw⟩ :=
        ih l (half l b) hl (cut.mp rfl) (fun t h => correct t (h.trans right))
      refine ⟨lo,hi,hout,hlo,hs,ht,hhi.trans right,?_⟩
      rw [hw,pow_succ,half]
      ring
    | false =>
      have low : ((half l b : ℚ):ℝ) ≤ s :=
        le_of_not_ge fun h => Bool.false_ne_true (cut.mpr h)
      obtain ⟨lo,hi,hout,hlo,hs,ht,hhi,hw⟩ := ih (half l b) b low hb correct
      refine ⟨lo,hi,hout,left.trans hlo,hs,ht,hhi,?_⟩
      rw [hw,pow_succ,half]
      ring

assert_kernel_only bracketM_steps
assert_kernel_only bracketM_congr
assert_kernel_only bracketM_spec

section Paths
variable {α : Type} [Fintype α] [DecidableEq α] (D : Formula α) (p : Potential α)
  (xs : List α) (full : ∀ i, i ∈ xs) (x y : α → ℚ) (l b : ℚ) (n : ℕ)

def runM := bracketM (fun t => checkPathM D p t xs full x y) l b n

def runCost := cost (fun t => (checkPathM D p t xs full x y).out)
  (fun t => checkedCost D p t xs full x y) l b n

theorem runM_steps : (runM D p xs full x y l b n).steps =
    runCost D p xs full x y l b n := by
  simp only [runM,bracketM_steps,checkPathM_steps,runCost]

theorem runM_spec (hc : IsCompact (below D p b))
    (path : JoinedIn (below D p b) (realPoint x) (realPoint y))
    (hl : (l:ℝ) ≤ barrier D p (realPoint x) (realPoint y)) :
    ∃ lo hi : ℚ, (runM D p xs full x y l b n).out = some (lo,hi) ∧
      l ≤ lo ∧ (lo:ℝ) ≤ barrier D p (realPoint x) (realPoint y) ∧
      barrier D p (realPoint x) (realPoint y) ≤ hi ∧ hi ≤ b ∧
      hi-lo = (b-l)/2^n ∧ JoinedIn (below D p hi) (realPoint x) (realPoint y) := by
  have eq := barrier_iff xs full hc path
  have correct (t : ℚ) (ht : t ≤ b) : ∃ j, (checkPathM D p t xs full x y).out = some j ∧
      (j = true ↔ barrier D p (realPoint x) (realPoint y) ≤ t) := by
    have ct := compact_lower hc (show (t:ℝ) ≤ b by exact_mod_cast ht)
    have spec := (checkPathM_spec D p t xs full x y).1
    cases h : (checkPathM D p t xs full x y).out with
    | none => rw [h] at spec; exact (spec ct).elim
    | some j => rw [h] at spec; exact ⟨j,rfl,spec.2.trans (eq _)⟩
  obtain ⟨lo,hi,hout,hlo,hs,ht,hhi,hw⟩ :=
    bracketM_spec _ _ l b n hl ((eq _).mp path) correct
  exact ⟨lo,hi,hout,hlo,hs,ht,hhi,hw,(eq _).mpr ht⟩

assert_kernel_only runM_steps
assert_kernel_only runM_spec
end Paths

/-- The hinge theorem permits one exact comparison in place of a general
path decision. The comparison and the full solver agree at every level. -/
def hingeTest (t : ℚ) := unitOp (some (decide (4 ≤ t)))

theorem specialized_eq {α : Type} [Fintype α] [DecidableEq α] (D : Formula α) (p : Potential α)
    (xs : List α) (full : ∀ i, i ∈ xs) (x y : α → ℚ)
    (hc : ∀ t : ℚ, IsCompact (below D p t))
    (spec : ∀ t : ℚ, ∃ j, (test t).out = some j ∧
      (j = true ↔ JoinedIn (below D p t) (realPoint x) (realPoint y))) (l b : ℚ) (n : ℕ) :
    (bracketM test l b n).out = (runM D p xs full x y l b n).out := by
  apply bracketM_congr test (fun t => checkPathM D p t xs full x y)
  intro t
  obtain ⟨j,hj,h⟩ := spec t
  exact hj.trans ((checkPathM_some D p t xs full x y (hc t) j).mpr h).symm

theorem hinge_eq (l b : ℚ) (n : ℕ) :
    (bracketM hingeTest l b n).out =
      (runM Hinge.hard Hinge.strain Hinge.vars Hinge.full Hinge.start Hinge.finish l b n).out := by
  refine specialized_eq hingeTest Hinge.hard Hinge.strain Hinge.vars Hinge.full
    Hinge.start Hinge.finish (fun t => Hinge.compact t) ?_ l b n
  intro t
  refine ⟨decide (4 ≤ t),rfl,?_⟩
  rw [Hinge.barrier,decide_eq_true_eq]
  norm_cast

theorem hinge_steps (l b : ℚ) (n : ℕ) :
    (bracketM hingeTest l b n).steps = 1 + 4*n := by
  induction n generalizing l b with
  | zero => rfl
  | succ n ih =>
    simp only [bracketM,Meter.next,hingeTest,unitOp]
    cases decide (4 ≤ half l b) <;> simp only [ih] <;> omega

assert_kernel_only hinge_eq
assert_kernel_only hinge_steps

-- Equality belongs to the feasible side. These replays execute the
-- hinge comparison, with output equivalence supplied by hinge_eq.
#guard (bracketM hingeTest 0 8 0).out == some (0,8)
#guard (bracketM hingeTest 0 8 1).out == some (0,4)
#guard (bracketM hingeTest 0 8 8).out == some (127/32,4)
#guard (bracketM hingeTest 0 5 5).out == some (125/32,65/16)
#guard (bracketM hingeTest 0 8 8).steps == 33

end TetraStereo.Combinatorics.Universal.Energy.Bisection
