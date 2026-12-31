import TetraStereo.KernelOnly
import TetraStereo.OneCenter.ExplicitHydrogens

/-!
# Two fused-ring spellings admitted by the certified OpenSMILES parser

Both closure digits occur at the first atom. The first junction therefore
reads its bracket hydrogen first, while the other reads its hydrogen
immediately after its predecessor. The two sources differ at just that
second mark. Their association with the two coordinate records is proved
separately by transport, never used as a parsing assumption.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolSpelling
open OneCenter

def source (cis : Bool) : String :=
  if cis then "[C@@H]12[C@@H](CCCC1)CCCC2" else "[C@@H]12[C@H](CCCC1)CCCC2"

private def extract : Except ParserError CertifiedChemistryNormalizationResult →
    Option CertifiedChemistryNormalizationResult
  | .ok c => some c
  | .error _ => none

private def intake (cis : Bool) :=
  extract (parseAndNormalizeOpenSMILESCertified (source cis))

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem accepted (cis : Bool) : (intake cis).isSome = true := by
  cases cis <;> decide +kernel

def cert (cis : Bool) : CertifiedChemistryNormalizationResult :=
  (intake cis).get (accepted cis)

theorem parse (cis : Bool) :
    parseAndNormalizeOpenSMILESCertified (source cis) = .ok (cert cis) := by
  have h : intake cis = some (cert cis) := (Option.some_get _).symm
  unfold intake at h
  cases eq : parseAndNormalizeOpenSMILESCertified (source cis) with
  | error err => rw [eq] at h; contradiction
  | ok c =>
    rw [eq] at h
    exact congrArg Except.ok (Option.some.inj h)

def expanded (cis : Bool) := (cert cis).result.parsed.withExplicitHydrogens

theorem admitted (cis : Bool) : (expanded cis).StereochemicalAdmissible :=
  RawMolecule.withExplicitHydrogens_preserves_stereochemicalAdmissible _
    (cert cis).stereochemicalAdmissible

theorem size (cis : Bool) : (expanded cis).atomCount = 28 := by
  cases cis <;> decide +kernel

theorem orders (cis : Bool) :
    (expanded cis).writtenNeighbors 0 = [10,5,9,1] ∧
    (expanded cis).writtenNeighbors 1 = [0,11,2,6] := by
  cases cis <;> decide +kernel

/-- Parsed indices to the public SDF order, including the 18 hydrogens. -/
private def lookup (i : Fin 28) : Fin 28 :=
  ([0,1,3,5,4,2,8,9,7,6,10,11,14,15,18,19,16,17,12,13,24,25,26,27,22,23,20,21]
    : List (Fin 28)).getD i.val 0

private def inverse (i : Fin 28) : Fin 28 :=
  ([0,1,5,2,4,3,9,8,6,7,10,11,18,19,12,13,16,17,14,15,26,27,24,25,20,21,22,23]
    : List (Fin 28)).getD i.val 0

def perm : Fin 28 ≃ Fin 28 where
  toFun := lookup
  invFun := inverse
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def toSDF (cis : Bool) : Fin (expanded cis).atomCount ≃ Fin 28 :=
  (finCongr (size cis)).trans perm

assert_kernel_only accepted
assert_kernel_only parse
assert_kernel_only admitted
assert_kernel_only size
assert_kernel_only orders
assert_kernel_only toSDF
end TetraStereo.Combinatorics.UniversalStereo.MolSpelling
