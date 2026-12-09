import Init

/-! Integer arithmetic of a single slab of the explicit polygonal construction in
tools/alkene_braid_family.py. Coordinates in each subinterval are affine. For
0 ≤ u ≤ d the scaled value is d times the value at the fractional height u/d.
The tests in the proof concern distinct branches at one common height. -/
namespace AlkeneBraidFamily

inductive Stage where | entry | middle | exit

def xpos (twist : Bool) (s : Int) (stage : Stage) (u d : Int) : Int :=
  match stage with
  | .entry => 5*s*d
  | .middle => if twist then 5*s*(d-2*u) else 5*s*d
  | .exit => if twist then -5*s*d else 5*s*d

def zmid (positive : Bool) (s d : Int) : Int :=
  if positive then -5*s*d else 5*s*d

/-- On the central diagonal of a half-twist the projected branches meet just
at the midpoint. There the heights are strictly ordered with the chosen sign. -/
theorem twistProjection (u d : Int) (hd : 0 < d) :
    (xpos true (-1) .middle u d = xpos true 1 .middle u d ↔ d = 2*u) ∧
    zmid true (-1) d > zmid true 1 d ∧ zmid false (-1) d < zmid false 1 d := by
  simp only [xpos, zmid, if_true, Bool.false_eq_true, if_false]
  omega

/-- Neither the two vertical sections nor any part of a straight-through slab
makes any additional mixed crossing. -/
theorem noOtherCrossings (u d : Int) (hd : 0 < d) (t : Bool) (stage : Stage) :
    xpos t (-1) .entry u d ≠ xpos t 1 .entry u d ∧
    xpos t (-1) .exit u d ≠ xpos t 1 .exit u d ∧
    xpos false (-1) stage u d ≠ xpos false 1 stage u d := by
  cases stage <;> cases t <;> simp [xpos] <;> omega

/-- In the xy plane, the central two projected tangents are (+10,+5) and
(-10,+5). Which strand is on top thus decides the crossing sign. -/
theorem diagonalDeterminant :
    (10 : Int)*5-5*(-10) > 0 ∧ (-10 : Int)*5-5*10 < 0 := by decide

def mixedSum (positive : Bool) : Nat → Int
  | 0 => 0
  | n+1 => (if positive then 1 else -1) + mixedSum positive n

theorem mixedSum_eq (p : Bool) (n : Nat) :
    mixedSum p n = (if p then (n : Int) else -(n : Int)) := by
  induction n with
  | zero => cases p <;> rfl
  | succ n ih => cases p <;> simp_all [mixedSum] <;> omega

/-- The linking number is half the mixed signed sum. In M slots the model
for each index i=0,…,2M realizes the distinct integer i−M. -/
theorem allSignedValues (M : Nat) (i : Fin (2*M+1)) :
    mixedSum (decide ((M : Int) ≤ (i.val : Int)))
      (2*Int.natAbs ((i.val : Int)-(M : Int))) = 2*((i.val : Int)-(M : Int)) := by
  rw [mixedSum_eq]
  by_cases h : (M : Int) ≤ (i.val : Int)
  · simp [h, Int.natAbs_of_nonneg (show 0 ≤ (i.val : Int)-(M : Int) by omega)]
  · simp [h, Int.ofNat_natAbs_of_nonpos (show (i.val : Int)-(M : Int) ≤ 0 by omega)] <;> omega

theorem indexSeparated (M : Nat) (i j : Fin (2*M+1)) (h : i ≠ j) :
    (i.val : Int)-(M : Int) ≠ (j.val : Int)-(M : Int) := by
  intro eq
  apply h
  exact Fin.ext (by omega)

end AlkeneBraidFamily
