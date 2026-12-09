import Init

/-! A degree-two coefficient in a three-component Wirtinger longitude. A diagram
consists of ordered walks with identified crossings and a separate crossing-sign
function. Its interpretation as the integral Milnor number uses the classical
longitude construction and vanishing pairwise linking. The mirror law here
is proved directly, for arbitrary lists and arbitrary integer weights. -/
namespace AlkeneTripleLink

abbrev Visit := Nat × Bool
abbrev Row := List Visit

def underFrom (other : Row) (v : Visit) : Bool := !v.2 && other.contains (v.1,true)
def overOn (other : Row) (v : Visit) : Bool := v.2 && other.contains (v.1,false)

def orderedPairs (first last : Visit → Bool) : Row → List (Nat × Nat)
  | [] => []
  | v::vs =>
    (if first v then (vs.filter last).map (fun w => (v.1,w.1)) else []) ++ orderedPairs first last vs

def weight (s : Nat → Int) : List (Nat × Nat) → Int
  | [] => 0
  | (a,b)::xs => s a * s b + weight s xs

def triple (a b c : Row) (s : Nat → Int) : Int :=
  weight s (orderedPairs (underFrom b) (overOn c) a) +
  weight s (orderedPairs (underFrom a) (underFrom b) c) -
  weight s (orderedPairs (underFrom a) (overOn c) b)

theorem weightMirror (s : Nat → Int) (xs) : weight (fun i => -(s i)) xs = weight s xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [weight, ih, Int.neg_mul_neg]

/-- Reflect the projection plane, carrying the camera with it: over/under
is unchanged and every crossing sign swaps. The triple coefficient is mirror-even. -/
theorem mirrorEven (a b c : Row) (s : Nat → Int) :
    triple a b c (fun i => -(s i)) = triple a b c s := by
  simp only [triple, weightMirror]

end AlkeneTripleLink

namespace AlkeneTripleLink

-- Raw signed diagrams recomputed from the deposited SDF coordinates.
set_option maxRecDepth 5000

def minusA : Row := [(1,true), (2,true), (3,true), (4,true), (5,false), (6,false), (7,false), (8,false)]
def minusB : Row := [(1,false), (9,false), (3,false), (10,true), (5,true), (11,true), (7,true), (12,false)]
def minusC : Row := [(10,false), (4,false), (11,false), (6,true), (12,true), (8,true), (9,true), (2,false)]
def minusS (i : Nat) : Int := (([0, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1] : List Int)[i]?).getD 0
example : triple minusA minusB minusC minusS = -1 := by decide

def plusA : Row := [(1,false), (2,false), (3,false), (4,true), (5,true), (6,true), (7,true), (8,false)]
def plusB : Row := [(9,false), (7,false), (10,false), (11,false), (12,false), (5,false), (13,true), (3,true), (14,true), (1,true)]
def plusC : Row := [(13,false), (4,false), (14,false), (2,true), (9,true), (8,true), (10,true), (11,true), (12,true), (6,false)]
def plusS (i : Nat) : Int := (([0, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1] : List Int)[i]?).getD 0
example : triple plusA plusB plusC plusS = 1 := by decide

def zeroA : Row := [(3,false), (2,false), (1,false), (4,false), (5,false), (6,false), (6,true), (5,true), (4,true), (1,true), (2,true), (3,true)]
def zeroB : Row := [(7,false), (7,true)]
def zeroC : Row := []
def zeroS (i : Nat) : Int := (([0, 1, -1, 1, -1, 1, -1, -1] : List Int)[i]?).getD 0
example : triple zeroA zeroB zeroC zeroS = 0 := by decide

end AlkeneTripleLink
