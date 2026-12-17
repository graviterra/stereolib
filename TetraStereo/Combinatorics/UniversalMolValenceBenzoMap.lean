import Mathlib.Data.List.Sort
import TetraStereo.Combinatorics.UniversalMolInput
import TetraStereo.Combinatorics.UniversalMolResonanceBenzoData

/-!
# Cross-checking the benzo[a]coronene connectivity

Source: NIST Chemistry WebBook, CAS 190-70-5,
https://webbook.nist.gov/cgi/cbook.cgi?ID=C190705&Units=CAL

The connectivity walk, its side paths and the hydrogen range are
transcribed below. The atom correspondence is a proposed permutation.
The kernel checks the walk against the literal transcription and the
permutation against the expanded SMILES, including all C-H attachments.
The name and correctness of the database entry remain external inputs.
The connectivity layer does not distinguish individual Kekulé forms.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo.Nist
open OneCenter MolQuery

def backbone : List ℕ :=
  [1,2,4,20,19,21,13,11,17,9,7,15,5,6,16,8,10,18,12,14,22,28,26,24,23,25,27,28]

/-- The only branching syntax in this specific connectivity layer is
a single unnested path, attached to a numbered atom occurring once. -/
def branch : ℕ → List ℕ
  | 19 => [3,1]
  | 22 => [20]
  | 26 => [18]
  | 24 => [16]
  | 23 => [15]
  | 25 => [17]
  | 27 => [21]
  | _ => []

def render : List ℕ → String
  | [] => ""
  | [x] => toString x
  | x::y::xs =>
    let segment := if (branch x).isEmpty then "-"
      else "(" ++ String.intercalate "-" ((branch x).map toString) ++ ")"
    toString x ++ segment ++ render (y::xs)

def inchi := "InChI=1S/C28H14/c1-2-4-20-19(3-1)21-13-11-17-9-7-15-5-6-16-8-10-18-12-14-22(20)28-26(18)24(16)23(15)25(17)27(21)28/h1-14H"

theorem transcript :
    "InChI=1S/C28H14/c" ++ render backbone ++ "/h1-14H" = inchi := by decide +kernel

def carbon : List ℕ := [27,25,23,24,26,28,22,20,4,2,1,3,19,21,13,11,17,9,7,15,5,6,16,8,10,18,12,14]

/-- Hydrogen attached to InChI carbon j is given auxiliary label 28+j. -/
def labels := carbon ++ (carbon.filter (· ≤ 14)).map (28 + ·)
def hydrogenated := (List.range 14).map (· + 1)
abbrev Edge := ℕ × ℕ

def edge (a b : ℕ) : Edge := (min a b,max a b)

def path (xs : List ℕ) : List Edge := xs.zipWith edge xs.tail

def heavy := path backbone ++ backbone.flatMap (fun i => path (i :: branch i))
def edges := heavy ++ hydrogenated.map (fun i => edge i (28+i))

def order (ds : List Edge) := ds.insertionSort (fun x y => 43*x.1+x.2 ≤ 43*y.1+y.2)

def relabel (b : RawBond) : Edge := edge (labels.getD b.source 0) (labels.getD b.target 0)

def elements := List.replicate 28 Element.C ++ List.replicate 14 Element.H

def read (m : RawMolecule) := (m.atoms.map AtomSpec.element, order (m.bonds.map relabel))

def probe (s : Except ParserError Cert) : Option (List Element × List Edge) :=
  match s with
  | .error _ => none
  | .ok c => some (read (expanded c))

theorem sizes : heavy.length = 35 ∧ edges.length = 49 ∧ labels.length = 42 := by decide +kernel

theorem bijective : labels.Perm ((List.range 42).map (· + 1)) := by
  have h : labels.insertionSort (· ≤ ·) = (List.range 42).map (· + 1) := by decide +kernel
  rw [← h]
  exact (List.perm_insertionSort _ labels).symm

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 18000 in
theorem replay : probe (parseAndNormalizeOpenSMILESCertified source) = some (elements,order edges) := by decide +kernel

private theorem extract (s : Except ParserError Cert) (a : probe s = some (elements,order edges)) :
    ∃ c, s = .ok c ∧
      (expanded c).atoms.map AtomSpec.element = elements ∧
      ((expanded c).bonds.map relabel).Perm edges := by
  cases s with
  | error e => simp [probe] at a
  | ok c =>
    simp only [probe,read,Option.some.injEq,Prod.mk.injEq] at a
    refine ⟨c,rfl,a.1,?_⟩
    have s : (order ((expanded c).bonds.map relabel)).Perm ((expanded c).bonds.map relabel) :=
      List.perm_insertionSort _ _
    rw [a.2] at s
    exact s.symm.trans (List.perm_insertionSort _ _)

theorem correspondence :
    ∃ c, parseAndNormalizeOpenSMILESCertified source = .ok c ∧
      (expanded c).atoms.map AtomSpec.element = elements ∧
      ((expanded c).bonds.map relabel).Perm edges :=
  extract _ replay

assert_kernel_only transcript
assert_kernel_only sizes
assert_kernel_only bijective
assert_kernel_only replay
assert_kernel_only correspondence
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo.Nist
