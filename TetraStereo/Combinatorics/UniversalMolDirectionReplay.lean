import TetraStereo.Combinatorics.UniversalMolDirectionQuery
import TetraStereo.Combinatorics.UniversalMolDirectionCycleSource
import TetraStereo.Combinatorics.UniversalMolDirectionPendants

/-!
# From a ring word to a concrete source string and a rational drawing

These are mathematical drawings with unconstrained lengths. For odd parity
only, the two hydrogens on the first joint are written explicitly. The last
direction is written on the closing digit, from the closing atom.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDirection.Replay
open OneCenter
open MolQuery (Policy Supply)

def slash : Option Bool → String
  | some true => "/"
  | some false => "\\"
  | none => ""

def branch (x : Option Bool) := if x.isSome then "(" ++ slash x ++ "[H])" else ""

def render : List Cycle.Ink → String
  | [] => ""
  | [j] => "=C" ++ slash j.shared ++ "1"
  | j :: js => "=C" ++ branch j.atSource ++ slash j.shared ++ "C" ++ branch j.atTarget ++ render js

def source (gs : List Geometry) := "C1" ++ render (Cycle.encode gs)

def free : Policy := { law := fun _ _ _ _ => {} }

/-- The order for odd parity is C₀ C₁ H₁ C₂ H₂ C₃ … C_last H₀ H₃ … H_last. -/
def atom (n : ℕ) (odd : Bool) (id : ℕ) : ℕ × Bool :=
  if !odd then (id % n,decide (n ≤ id))
  else if id < 2 then (id,false)
  else if id = 2 then (1,true)
  else if id = 3 then (2,false)
  else if id = 4 then (2,true)
  else if id < n+2 then (id-2,false)
  else if id = n+2 then (0,true)
  else (id-n,true)

def drawingFor (src gs : List Geometry) : Supply :=
  let n := 2*gs.length
  let w := fun i : ℕ => if i % 2 = 0 then gs[i/2]? else none
  let odd := decide (src.count .Z % 2 = 1)
  fun id k =>
    let (i,h) := atom n odd id
    if h then Pendants.gridH (n-1) w i k else (Turns.grid w i k : ℚ)

def drawing (gs : List Geometry) := drawingFor gs gs

def verdict (src : String) (r : Supply) (strict : Bool := true) : String :=
  match run src free (some r) strict with
  | .error _ => "parse error"
  | .ok none => "unsupported"
  | .ok (some true) => "pass"
  | .ok (some false) => "fail"

def words : ℕ → List (List Geometry)
  | 0 => [[]]
  | k+1 => (words k).flatMap fun gs => [.E :: gs, .Z :: gs]

def trial (gs : List Geometry) :=
  let s := source gs
  (s,verdict s (drawing gs))

def matrixLine (gs : List Geometry) : Bool :=
  match parseAndNormalizeOpenSMILESCertified (source gs) with
  | .error _ => false
  | .ok c =>
    let m := MolQuery.expanded c
    match compile? m with
    | none => false
    | some ds =>
      m.atomCount == 4 * gs.length && ds.length == 3 * gs.length &&
      (words gs.length).all fun hs =>
        check (List.finRange m.atomCount) ds
          (MolQuery.restrictTo m (drawingFor gs hs)) == (gs == hs)

def probe (n : ℕ) : IO Unit := do
  for gs in words n do
    let (s,v) := trial gs
    if v != "pass" then throw (IO.userError (s ++ " " ++ v))
    if !matrixLine gs then throw (IO.userError ("wrong reading " ++ s))
  IO.println s!"{(words n).length} strict placements, {((words n).length)^2} directional comparisons"

def alkene : Supply := fun i =>
  [![0,1,0],![0,0,0],![1,0,0],![1,-1,0],![0,-1,0],![1,1,0]].getD i ![0,0,0]

def mixed : Supply := fun i =>
  [![-2,3,1],![-1,1,0],![-2,1,0],![0,0,0],![2,0,0],![3,-1,0],
    ![-3,4,1],![-3,3,2],![-1,1,-1],![0,-1,0],![2,1,0]].getD i ![0,0,0]

def profile (src : String) : Option (Option ℕ) :=
  match parseAndNormalizeOpenSMILESCertified src with
  | .error _ => none
  | .ok c => some ((compile? (MolQuery.expanded c)).map List.length)


/-- A saturated continuation after the first double bond. The methylene
hydrogens sit above and below the page. No angle law is imposed. -/
def octene (g : Geometry) : Supply := fun id k =>
  let w := fun i : ℕ => if i == 0 then some g else none
  if id < 8 then Turns.grid w id k
  else if id < 10 then Pendants.gridH 7 w (id-8) k
  else if k == 2 then (if id%2 == 0 then 1 else -1)
  else Turns.grid w ((id-10)/2+2) k

/-- Same two strings as the independent H-removal experiment. The first
source numbers H₀ before C₀, then H₇ before the appended H₁ … H₆. -/
def collision : Bool :=
  let a := "[H]\\C1=C\\C=C/C=C\\C=C1/[H]"
  let b := "C1=C/C=C\\C=C/C=C/1"
  let left : List Geometry := [.Z,.Z,.Z,.E]
  let right : List Geometry := [.E,.Z,.Z,.E]
  let old := fun (gs : List Geometry) (i : ℕ) =>
    drawingFor [] gs (if i == 0 then 8 else if i == 9 then 15 else i-1)
  verdict a (old left) == "pass" && verdict a (old right) == "fail" &&
  verdict b (drawing right) == "pass" && verdict b (drawing left) == "fail"

def closureMatrix : Bool :=
  ["C/1=C/CCCCCC1","C1=C/CCCCCC\\1","C1=C/CCCCCC/1"].all fun s =>
    let cis := s != "C1=C/CCCCCC/1"
    verdict s (octene .Z) == (if cis then "pass" else "fail") &&
      verdict s (octene .E) == (if cis then "fail" else "pass")

def regression : Bool :=
  collision && closureMatrix &&
  verdict "F/C=C/F" alkene == "pass" &&
  verdict "C(\\F)=C/F" (fun i => alkene (if i == 0 then 1 else if i == 1 then 0 else i)) == "pass" &&
  verdict "F/C=C\\F" alkene == "fail" &&
  verdict "N[C@H](F)/C=C/F" mixed == "pass" &&
  verdict "N[C@@H](F)/C=C/F" mixed == "fail" &&
  verdict "N[C@H](F)/C=C\\F" mixed == "fail" &&
  (["F/C=C/C=C/F","F/C=C/C=C","C/C(\\F)=C/F","F/C=C","F/C=C=C/F","C/1=C/CCCCCC1",
    "C1=C/CCCCCC\\1"].map profile ==
    [some (some 6), some (some 3), some none, some none, some none, some (some 3), some (some 3)])

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Both ends of a ring digit can express the same selected direction. -/
theorem closing :
    profile "C/1=C/CCCCCC1" = some (some 3) ∧
    profile "C1=C/CCCCCC\\1" = some (some 3) := by decide +kernel

theorem awkward : source [.Z,.Z,.Z,.E] = "C1=C(\\[H])C(\\[H])=C/C=C\\C=C\\1" ∧
    profile (source [.Z,.Z,.Z,.E]) = some (some 12) := by decide +kernel

assert_kernel_only closing
assert_kernel_only awkward

-- Compiled regression tests, separate from the kernel theorems above.
#eval show IO Unit from do
  if !regression then throw (IO.userError "directional regression")
  probe 3
  probe 4

end TetraStereo.Combinatorics.UniversalStereo.MolDirection.Replay
