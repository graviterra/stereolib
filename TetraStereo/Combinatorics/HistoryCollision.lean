import Mathlib.Logic.Equiv.Basic

/-! Finite checks supporting the covariance obstruction. Binary vectors
are numbered 0 through 7, and a marked pair is {0,v}. -/
namespace Graviterra.HistoryCollision

def mark (v x : Nat) : Bool := x == 0 || x == v
def star (x : Nat) : List Nat := [x, x ^^^ 1, x ^^^ 2, x ^^^ 4]
def flat (v x : Nat) : Bool :=
  (star x).all (fun y => mark v x == mark v y)
def centres (v : Nat) : List Nat := (List.range 8).filter (flat v)

/-- Conditional covariances in units of 1/8. -/
theorem all_directions : (List.range 7).map (fun i => (centres (i+1)).length)
    = [2,2,2,2,2,2,0] := by decide

def mix (x : Nat) : Nat := if x % 2 == 1 then x ^^^ 6 else x

theorem mixes_pair :
    (List.range 8).all (fun x =>
      (mix (mix x) == x) && (mark 1 x == mark 7 (mix x))) = true := by decide

theorem linear :
    (List.range 8).all (fun x => (List.range 8).all
      (fun y => mix (x ^^^ y) == (mix x ^^^ mix y))) = true := by decide

theorem changed : centres 1 = [6,7] ∧ centres 7 = [] := by decide

/-- Any four-point probe. Reorder eight points so that its four
members come first. Of all 28 possible marked pairs, only the six
pairs on the other four points have constant indicator on the probe. -/
def pairs : List (Nat × Nat) :=
  (List.range 8).flatMap fun x =>
    ((List.range 8).filter (fun y => decide (x < y))).map (fun y => (x,y))

theorem misses :
    pairs.length = 28 ∧
    (pairs.filter (fun p =>
      (List.range 4).all (fun x => x != p.1 && x != p.2))).length = 6 := by decide

/-- Aggregate deficit from the target 1/4 for mass 6 over 28 tests,
expressed with a common positive denominator D. -/
theorem forced_loss (D score : Nat) (pos : 0 < D) (mass : score = 6 * D) :
    4 * score + 4 * D = 28 * D ∧ 4 * score < 28 * D := by omega

#print axioms all_directions
#print axioms mixes_pair
#print axioms linear
#print axioms changed
#print axioms misses
#print axioms forced_loss
end Graviterra.HistoryCollision

