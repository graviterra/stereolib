import TetraStereo.Combinatorics.UniversalCellAlgebraicMeter

/-!
# Small exact root-code replays

The singleton example performs the full symbolic guard resolution.
The remaining tests insert a rational comparison point before the
signed queries. This avoids constructing a symbolic rank tree for
an unknown argument when the comparison point is already known.
-/

namespace TetraStereo.Combinatorics.Universal.Cell.AlgebraicReplay

open HexagonCage.Runtime Work Polynomial

def linear : Formula Unit := .eq (.var ()) 3

#guard ((singletonCodeM linear).out,(singletonCodeM linear).steps) = (([-3,1],0),70589)

def probeM (x : ℚ) : Branch Unit ℤ → Meter ℤ
  | .leaf k => unitOp k
  | .fork g l r => (checkM (fun _ => x) g).next fun b =>
    if b then probeM x l else probeM x r

theorem probeM_out (x : ℚ) (t : Branch Unit ℤ) :
    (probeM x t).out = t.read (fun _ => x) := by
  classical
  induction t with
  | leaf => rfl
  | fork g l r hl hr =>
    simp only [probeM,Meter.next,checkM_out,Formula.check_iff,Branch.read]
    split <;> assumption

def rationalQueryM (q : List ℚ) (a : ℚ) : Meter (Branch Unit ℤ) :=
  (emit q fun c => unitOp (Expr.rat c)).next fun f =>
    tallyM (queryM f) [1] [([.rat a,-1],1)]

theorem rationalQueryM_spec (q : List ℚ) (a : ℚ) :
    (rationalQueryM q a).out.read (fun _ => (0:ℝ)) = 4 * (rootRank q a : ℤ) := by
  classical
  simp only [rationalQueryM,Meter.next,emit,unitOp,tallyM_out,queryM_out]
  rw [read_tally _ _ _ (read_rootQuery _ _),rational_spec]
  have pos (u : ℝ) : sign u = 1 ↔ 0 < u := by
    rcases lt_trichotomy u 0 with l|e|g
    · simp [sign_neg l,not_lt.mpr l.le]
    · simp [e]
    simp [sign_pos g,g]
  have e (x : ℝ) : weight (fun _ : Unit => (0:ℝ)) x [1] [([.rat a,-1],1)] =
      if x < a then (1:ℤ) else 0 := by simp [weight,matchAt,pos]
  simp [e,rootRank,realRoots]

def rankAtM (q : List ℚ) (x : ℚ) :=
  ((rationalQueryM q x).next (probeM 0)).localOp fun k => k.toNat / 4

theorem rankAtM_out (q : List ℚ) (x : ℚ) : (rankAtM q x).out = rootRank q x := by
  simp only [rankAtM,Meter.localOp,Meter.next,probeM_out,Rat.cast_zero,rationalQueryM_spec]
  omega

/- For X²−9 the two real roots have indices 0 and 1. -/
#guard ([-3,3] : List ℚ).map (fun x => (rankAtM [-9,0,1] x).out) = [0,1]

/- For (X−1)² the double root counts only once. -/
#guard ([1,2] : List ℚ).map (fun x => (rankAtM [1,-2,1] x).out) = [0,1]

/- The roots of X²−2 lie one per interval (−2,−1) and (1,2). -/
#guard ([-2,-1,1,2] : List ℚ).map (fun x => (rankAtM [-2,0,1] x).out) = [0,1,1,2]

assert_kernel_only rankAtM_out

end TetraStereo.Combinatorics.Universal.Cell.AlgebraicReplay
