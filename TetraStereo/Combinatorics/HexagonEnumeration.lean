import Mathlib.Data.Int.Basic
import TetraStereo.KernelOnly

/-!
# The seven-rung planar enumeration

The normalized coordinates are (x / D, y √8 / D). Each rung stores the
common projection of its two rail sites and the projection of its middle
site. We check both disjoint rail intervals and equal-height sections of
all rung pairs using integer determinants. Nothing is delegated to native
evaluation. This is the finite calculation for the planar parametrization.
-/

namespace TetraStereo.Combinatorics.HexagonEnumeration

abbrev Point := ℤ × ℤ
abbrev Rung := Point × Point

def D : ℤ := 2 * 3^7

/-- Positions 1 to 5 are the five hands. Positions 0 and 6 record the ends. -/
def turn (m i : ℕ) : Bool := (m / 2^i) % 2 == 1

def add (a b : Point) : Point := (a.1+b.1, a.2+b.2)
def sub (a b : Point) : Point := (a.1-b.1, a.2-b.2)
def mul (k : ℤ) (a : Point) : Point := (k*a.1, k*a.2)
def div (a : Point) (k : ℤ) : Point := (a.1/k, a.2/k)
def cross (a b : Point) : ℤ := a.1*b.2 - a.2*b.1
def dot (a b : Point) : ℤ := a.1*b.1 + a.2*b.2

/-- Numerators for rotation by ±arccos(1/3) in the scaled basis. -/
def rotate3 (v : Point) (left : Bool) : Point :=
  if left then (v.1-8*v.2, v.1+v.2) else (v.1+8*v.2, v.2-v.1)

def virtual (m : ℕ) : Point := div (rotate3 (D,0) (!turn m 0)) 3

def stepRung (m i : ℕ) (y u : Point) : Rung × Point :=
  let v := div (rotate3 u (turn m i)) 3
  ((y, add y (div (sub u v) 2)),v)

def trace (m : ℕ) : ℕ → ℕ → Point → Point → List Rung
  | 0, _, _, _ => []
  | n+1, i, y, u =>
    let (r,v) := stepRung m i y u
    r :: trace m n (i+1) (add y v) v

def place (m : ℕ) : List Rung := trace m 7 0 (0,0) (virtual m)

/-- Check that every rotation and every middle-site calculation divides
exactly, and that the first physical direction is the reference axis. -/
def exactSteps (m : ℕ) : ℕ → ℕ → Point → Point → Bool
  | 0, _, _, _ => true
  | n+1, i, y, u =>
    let (r,v) := stepRung m i y u
    (i != 0 || v == (D,0)) &&
      mul 3 v == rotate3 u (turn m i) &&
      mul 2 (sub r.2 y) == sub u v &&
      exactSteps m n (i+1) (add y v) v

def exactTrace (m : ℕ) : Bool :=
  mul 3 (virtual m) == rotate3 (D,0) (!turn m 0) &&
    exactSteps m 7 0 (0,0) (virtual m)

/-- A common height would force zero on the interval between these
two differences. An unweighted dot product suffices on collinear pairs. -/
def distinctRungs (r s : Rung) : Bool :=
  let a := sub r.1 s.1
  let b := sub r.2 s.2
  cross a b != 0 || decide (0 < dot a b)

def clearRungs : List Rung → Bool
  | [] => true
  | r :: rs => rs.all (distinctRungs r) && clearRungs rs

def inside (det x : ℤ) : Bool := decide (min 0 det ≤ x ∧ x ≤ max 0 det)

/-- Closed-segment test, including endpoint contacts and collinear overlap. -/
def apart (a b c d : Point) : Bool :=
  let u := sub b a
  let v := sub d c
  let w := sub c a
  let det := cross u v
  if det == 0 then
    let e := dot u w
    let f := dot u (sub d a)
    cross u w != 0 || decide (dot u u < min e f ∨ max e f < 0)
  else
    !(inside det (cross w v) && inside det (cross w u))

def clearOf (a b : Point) : List Rung → Bool
  | c :: d :: rest => apart a b c.1 d.1 && clearOf a b (d :: rest)
  | _ => true

def clearRails : List Rung → Bool
  | a :: b :: rest => clearOf a.1 b.1 rest && clearRails (b :: rest)
  | _ => true

def valid (m : ℕ) : Bool := clearRungs (place m) && clearRails (place m)

def words : List ℕ := List.range 128
def accepted : List ℕ := words.filter valid

def request (m released : ℕ) : Bool :=
  (released == 1 || !turn m 1) && (released == 2 || turn m 2) &&
  (released == 3 || turn m 3) && (released == 4 || turn m 4) &&
  (released == 5 || !turn m 5)

def releasing (i : ℕ) : List ℕ := accepted.filter (fun m => request m i)

/-- All binary choices, with the first Boolean changing most often. -/
def patterns : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (patterns n).flatMap fun w => [false :: w, true :: w]

theorem label_check : words.map (fun m => (List.range 7).map (turn m)) =
    patterns 7 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem exact_check : words.all exactTrace = true := by decide +kernel

set_option maxHeartbeats 12000000 in
/-- The exact result of the two planar intersection tests. -/
theorem table : accepted = [
    2,3,4,5,6,7,8,9,10,11,12,13,15,16,18,19,20,21,22,23,24,25,26,27,31,32,
    36,37,38,39,40,41,42,43,44,45,47,48,50,51,52,53,54,55,
    72,73,74,75,76,77,79,80,82,83,84,85,86,87,88,89,90,91,95,96,
    100,101,102,103,104,105,106,107,108,109,111,112,114,115,116,117,118,119,
    120,121,122,123,124,125] := by decide +kernel

theorem total : accepted.length = 88 := by rw [table]; decide +kernel

theorem masks :
    releasing 0 = [] ∧ releasing 1 = [31,95] ∧ releasing 2 = [24,25,88,89] ∧
    releasing 3 = [20,21,84,85] ∧ releasing 4 = [12,13,76,77] ∧
    releasing 5 = [124,125] := by
  unfold releasing
  rw [table]
  decide +kernel

theorem counts :
    (releasing 0).length = 0 ∧ (releasing 1).length = 2 ∧
    (releasing 2).length = 4 ∧ (releasing 3).length = 4 ∧
    (releasing 4).length = 4 ∧ (releasing 5).length = 2 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := masks
  rw [h₀,h₁,h₂,h₃,h₄,h₅]
  decide

assert_kernel_only label_check
assert_kernel_only exact_check
assert_kernel_only table
assert_kernel_only total
assert_kernel_only masks
assert_kernel_only counts

end TetraStereo.Combinatorics.HexagonEnumeration
