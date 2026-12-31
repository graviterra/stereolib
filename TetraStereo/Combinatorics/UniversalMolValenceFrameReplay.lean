import TetraStereo.Combinatorics.UniversalMolValenceFrameLift
import TetraStereo.Combinatorics.UniversalMolInput

/-!
# Replaying the pyramidal row through the real source parser

The ring root and non-root spellings exchange the atom numbers of
P and F. The closure neighbour O occupies the written digit slot.
These checks isolate the mark and injectivity, without imposing
distances, bond angles or energetic admissibility.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Frame.Replay
open OneCenter
open MolQuery (expanded Supply)

abbrev Signature := ℕ × ℕ × ℕ × ℕ × Sense

def inspect (src : String) : Option (ℕ × Bool × Signature) := do
  let c ← (parseAndNormalizeOpenSMILESCertified src).toOption
  let m := expanded c
  let [.hand i a b d s] ← compile? m | none
  some (m.atomCount,(MolFrame.compile? m).isSome,i.val,a.val,b.val,d.val,s)

def run (src : String) (q : Supply) : Option Bool := do
  let c ← (parseAndNormalizeOpenSMILESCertified src).toOption
  let m := expanded c
  let cs ← compile? m
  return check (List.finRange m.atomCount) cs (MolQuery.restrictTo m q)

def drawing (first : Bool) (s : ℚ) : Supply := fun i =>
  let p : Fin 3 → ℚ := ![0,0,0]
  let f : Fin 3 → ℚ := ![-1,s,-1]
  [if first then p else f,if first then f else p,
   ![0,0,1],![1,0,1],![1,0,0],![-1,1,2],![-1,-1,2],![2,1,2],![2,-1,2]].getD i p

theorem run_iff {src : String} {c : MolQuery.Cert}
    (parse : parseAndNormalizeOpenSMILESCertified src = .ok c) (q : Supply) :
    run src q = some true ↔
      let m := expanded c
      let p := decode (fun i => (MolQuery.restrictTo m q i : ℝ))
      Function.Injective p ∧ Lifted m p (canonical m p) := by
  simp only [run,parse,Except.toOption,Option.pure_def]
  rw [← compiled_lift_iff]
  cases h : compile? (expanded c) with
  | none => simp [h]
  | some ds =>
    simp [h,check_iff _ _ _ List.mem_finRange,Realizes]

set_option synthInstance.maxSize 512
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem ring_digits :
    inspect "[P@@]1(F)CCO1" = some (9,false,0,1,4,2,.negative) ∧
    inspect "F[P@@]1CCO1" = some (9,false,1,0,4,2,.negative) := by decide +kernel

/-- Same parity row for both sulfinate spellings used in Examples.SmilesTetrahedral.
This does not equate their bond orders or electron budgets. -/
theorem sulfinate :
    inspect "C[S@@](OC)=O" = some (11,false,1,0,2,4,.negative) ∧
    inspect "C[S+@@](OC)[O-]" = some (11,false,1,0,2,4,.negative) := by decide +kernel

theorem pyramid_fit :
    run "[P@@]1(F)CCO1" (drawing true 1) = some true := by decide +kernel

assert_kernel_only run_iff
assert_kernel_only ring_digits
assert_kernel_only sulfinate
assert_kernel_only pyramid_fit

-- The planar test keeps all sites distinct.
#guard [1,-1,0].all fun s =>
  let neg := some (s == (1 : ℚ))
  let pos := some (s == (-1 : ℚ))
  run "[P@@]1(F)CCO1" (drawing true s) == neg &&
    run "[P@]1(F)CCO1" (drawing true s) == pos &&
    run "F[P@@]1CCO1" (drawing false s) == neg &&
    run "F[P@]1CCO1" (drawing false s) == pos

end TetraStereo.Combinatorics.UniversalStereo.Valence.Frame.Replay
