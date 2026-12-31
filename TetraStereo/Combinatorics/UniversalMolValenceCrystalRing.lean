import TetraStereo.Combinatorics.UniversalMolValenceCrystalRead
import TetraStereo.Combinatorics.UniversalMolInput

/-!
# Reconstructing the constitutional ring and its two local marks

We supply the SMILES serializations of structure 1. C4 is written after C3 in the order C3, C17, C11, C5.
Sulfur is reached from O2. Its ring digit precedes C2, so the
written order O2, C10, C2 reverses the last two arms of the
determinant calculation. Bonds, energies, and full crystal refinement
are outside this local parity replay.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Crystal
open OneCenter HexagonStrip
open MolQuery (expanded)

def source (flipS flipC : Bool) :=
  "O=" ++ (if flipS then "[S@@]" else "[S@]") ++ "1C(C)(C)C" ++
    (if flipC then "[C@@]" else "[C@]") ++ "(C)(c2ccc(O)cc2)c2ccccc21"

def sense (flip : Bool) := if flip then Sense.negative else Sense.positive

def rows {n : ℕ} (h : n = 41) (flipS flipC : Bool) : List (Constraint (Fin n)) :=
  [.hand ⟨1,by omega⟩ ⟨0,by omega⟩ ⟨20,by omega⟩ ⟨2,by omega⟩ (sense flipS),
   .hand ⟨15,by omega⟩ ⟨5,by omega⟩ ⟨7,by omega⟩ ⟨8,by omega⟩ (sense flipC)]

def marked (flipS flipC : Bool) : Bool :=
  match parseAndNormalizeOpenSMILESCertified (source flipS flipC) with
  | .error _ => false
  | .ok c =>
    let m := expanded c
    if h : m.atomCount = 41 then
      decide (Frame.compile? m = some (rows h flipS flipC))
    else false

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

theorem written (flipS flipC : Bool) : marked flipS flipC = true := by
  cases flipS <;> cases flipC <;> decide +kernel

theorem parsed (flipS flipC : Bool) :
    ∃ c, parseAndNormalizeOpenSMILESCertified (source flipS flipC) = .ok c ∧
      ∃ h : (expanded c).atomCount = 41,
        Frame.compile? (expanded c) = some (rows h flipS flipC) := by
  have ok := written flipS flipC
  unfold marked at ok
  cases e : parseAndNormalizeOpenSMILESCertified (source flipS flipC) with
  | error _ => simp [e] at ok
  | ok c =>
    refine ⟨c,rfl,?_⟩
    simp only [e] at ok
    split at ok
    · next h => exact ⟨h, of_decide_eq_true ok⟩
    contradiction

assert_kernel_only written
assert_kernel_only parsed
end TetraStereo.Combinatorics.UniversalStereo.Valence.Crystal
