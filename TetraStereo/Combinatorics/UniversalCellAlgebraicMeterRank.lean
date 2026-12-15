import TetraStereo.Combinatorics.UniversalCellAlgebraicMeterPoly
import TetraStereo.Combinatorics.UniversalCellAlgebraicRank

/-!
# Arithmetic RAM work to select a real root by rank

Construction pays for the coefficient list and the two signed root
queries in the positive-sign indicator. The entire symbolic query tree
is built. When probing it at a singleton, only guards along the selected
branch incur satisfiability tests. These are separate from the two root
queries and may themselves require substantial elimination work.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open HexagonCage.Runtime Work

def queryAtM (s : Formula Unit) : Branch Unit ℤ → Meter ℤ
  | .leaf k => unitOp k
  | .fork g l r =>
    ((unitOp (s.and g)).next (decideSatM [()])).next fun yes =>
      if yes then queryAtM s l else queryAtM s r

def queryAtCost (s : Formula Unit) : Branch Unit ℤ → ℕ
  | .leaf _ => 1
  | .fork g l r =>
    1 + work [()] (s.and g) + 1 +
      (if decideSat [()] (s.and g) then queryAtCost s l else queryAtCost s r) + 1

@[simp] theorem queryAtM_out (s : Formula Unit) (t : Branch Unit ℤ) :
    (queryAtM s t).out = queryAt s t := by
  induction t with
  | leaf => rfl
  | fork g l r hl hr =>
    simp only [queryAtM,Meter.next,unitOp,decideSatM_out,queryAt]
    split <;> assumption

theorem queryAtM_steps (s : Formula Unit) (t : Branch Unit ℤ) :
    (queryAtM s t).steps = queryAtCost s t := by
  induction t with
  | leaf => rfl
  | fork g l r hl hr =>
    simp only [queryAtM,Meter.next,unitOp,decideSatM_out,decideSatM_steps,queryAtCost]
    split <;> simp only [hl,hr]

def rankQueryM (q : List ℚ) : Meter (Branch Unit ℤ) :=
  (emit q fun c => unitOp (Expr.rat c)).next fun f =>
    tallyM (queryM f) [1] [([.var (),-1],1)]

def rankQueryCost (q : List ℚ) : ℕ :=
  let f : UP Unit := q.map Expr.rat
  let p : UP Unit := [.var (),-1]
  let w := UP.times [1] p
  let u := UP.times w p
  let a := rootQuery f u
  let b := rootQuery f w
  let combine := nodes a + leaves a * (nodes b + leaves b)
  let queries := (queryM f u).steps + 1 + ((queryM f w).steps + 1 + combine + 1) + 1
  loop q.length 1 + ((timesM [1] p).steps + ((timesM w p).steps + queries + 1) + 1) + 1

@[simp] theorem rankQueryM_out (q : List ℚ) : (rankQueryM q).out = rankQuery q := by
  simp only [rankQueryM,Meter.next,emit,unitOp,tallyM_out,queryM_out,rankQuery]

theorem rankQueryM_steps (q : List ℚ) : (rankQueryM q).steps = rankQueryCost q := by
  simp only [rankQueryM,Meter.next,emit,unitOp,cells_const,tallyM,timesM_out,one_ne_zero,
    ↓reduceIte,true_or,Meter.localOp,id,queryM_out,combineM_steps,rankQueryCost]

/-- The surcharge counts just the two Tarski queries that construct
the rank test. It excludes the later tests at fork nodes. -/
theorem rank_calls (q : List ℚ) :
    let f : UP Unit := q.map Expr.rat
    let C : Conditions Unit := [([.var (),-1],1)]
    (tallyM (surcharge (queryM f)) [1] C).steps =
      (tallyM (queryM f) [1] C).steps + 2 := by
  exact exact_calls _ _ _ (by simp)

def encodeRootM (s : Formula Unit) (q : List ℚ) : Meter RootCode :=
  ((rankQueryM q).next (queryAtM s)).localOp fun z => (q,z.toNat / 4)

def encodeRootCost (s : Formula Unit) (q : List ℚ) :=
  rankQueryCost q + queryAtCost s (rankQuery q) + 1 + 1

@[simp] theorem encodeRootM_out (s : Formula Unit) (q : List ℚ) :
    (encodeRootM s q).out = encodeRoot s q := by
  simp only [encodeRootM,Meter.localOp,Meter.next,rankQueryM_out,queryAtM_out,encodeRoot]

theorem encodeRootM_steps (s : Formula Unit) (q : List ℚ) :
    (encodeRootM s q).steps = encodeRootCost s q := by
  simp only [encodeRootM,Meter.localOp,Meter.next,rankQueryM_out,queryAtM_steps,
    rankQueryM_steps,encodeRootCost]

assert_kernel_only queryAtM_out
assert_kernel_only queryAtM_steps
assert_kernel_only rank_calls
assert_kernel_only rankQueryM_out
assert_kernel_only rankQueryM_steps
assert_kernel_only encodeRootM_out
assert_kernel_only encodeRootM_steps

end TetraStereo.Combinatorics.Universal.Cell
