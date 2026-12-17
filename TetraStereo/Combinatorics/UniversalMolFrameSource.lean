import TetraStereo.Combinatorics.UniversalMolFrame
import TetraStereo.UniversalProof.agent_149.HydrogenWrittenNeighborRecovery
import TetraStereo.OneCenter.SmilesTetrahedral
import TetraStereo.OneCenter.AuthoritativeLocalizedTetrahedralDescriptor

/-!
# Source fidelity of the written tetrahedral compiler

All the quantifiers over marked centers on the right of `source_iff`
refer to the original parser graph. Its written row is extended by the
source-aware inline-hydrogen block before evaluating its oriented volume.
The expansion introduces neither new labels nor extra marked centers.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolFrame
open OneCenter HexagonStrip
open TetraStereo.UniversalProof.Agent101.PositiveHydrogenAtomTransport
open TetraStereo.UniversalProof.Agent149.HydrogenWrittenNeighborRecovery

private theorem lookup (m : RawMolecule) (i : Fin m.atomCount) :
    m.atomAt? i.val = some (m.atoms.get i) := listGet?_eq_some_get _ _

/-- Each parity mark, and its original position, survives expansion. -/
theorem old_mark (m : RawMolecule) (well : m.WellFormed) (i : Fin m.atomCount) :
    mark m.withExplicitHydrogens ⟨i.val,lt_of_lt_of_le i.isLt (withExplicitHydrogens_atomCount_le m)⟩ =
      mark m i := by
  let j : Fin m.withExplicitHydrogens.atomCount :=
    ⟨i.val,lt_of_lt_of_le i.isLt (withExplicitHydrogens_atomCount_le m)⟩
  have spec := withExplicitHydrogens_originalAtom m well i.val _ (lookup m i)
  have same := Option.some.inj ((lookup _ j).symm.trans spec)
  change (m.withExplicitHydrogens.atoms.get j).tetrahedral? = _
  rw [same]
  rfl

/-- Every newly appended atom is unmarked. -/
theorem fresh_unmarked (m : RawMolecule) (well : m.WellFormed)
    (j : Fin m.withExplicitHydrogens.atomCount) (fresh : m.atomCount ≤ j.val) :
    mark m.withExplicitHydrogens j = none := by
  have spec := (withExplicitHydrogens_freshAtom m well j.val _ fresh (lookup _ j)).1
  rw [mark,spec]
  rfl

theorem transport (m : RawMolecule) (well : m.WellFormed) (exact : m.WrittenNeighborExact)
    (P : TetrahedralInputParity → List ℕ → Prop) :
    (∀ (i : Fin m.withExplicitHydrogens.atomCount) t, mark m.withExplicitHydrogens i = some t →
      P t (m.withExplicitHydrogens.writtenNeighbors i.val)) ↔
    (∀ (i : Fin m.atomCount) t, mark m i = some t → P t (materializedWrittenRow m i.val)) := by
  constructor
  · intro h i t ht
    rw [← withExplicitHydrogens_writtenNeighbors m well exact i.val i.isLt]
    exact h _ t ((old_mark m well i).trans ht)
  intro h j t ht
  by_cases orig : j.val < m.atomCount
  · let i : Fin m.atomCount := ⟨j.val,orig⟩
    rw [withExplicitHydrogens_writtenNeighbors m well exact j.val orig]
    exact h i t ((old_mark m well i).symm.trans ht)
  rw [fresh_unmarked m well j (Nat.le_of_not_gt orig)] at ht
  contradiction

/-- Exactly four actual ligand slots are required, counting the H expansion. -/
theorem supports_source (m : RawMolecule) (well : m.WellFormed) (exact : m.WrittenNeighborExact) :
    (compile? m.withExplicitHydrogens).isSome = true ↔
      ∀ (i : Fin m.atomCount) t, mark m i = some t →
        (m.writtenNeighbors i.val).length + m.hydrogenCountAt i.val = 4 := by
  rw [expanded_iff,Supported,transport m well exact (fun _ l => l.length = 4)]
  have length (j : ℕ) : (materializedWrittenRow m j).length =
      (m.writtenNeighbors j).length + m.hydrogenCountAt j := by
    unfold materializedWrittenRow
    rw [(RawMolecule.insertHydrogenInOrder_perm _ _ _).length_eq]
    simp [materializedHydrogenIds,Nat.add_comm]
  simp only [length]

/-- The requested order is specified directly by the source row and the
fresh H indices. The original row already includes any ring-closure slots. -/
def SourceHolds (m : RawMolecule) (p : Fin m.withExplicitHydrogens.atomCount → V) : Prop :=
  ∀ (i : Fin m.atomCount) t, mark m i = some t →
    ∃ a b c d : Fin m.withExplicitHydrogens.atomCount,
      materializedWrittenRow m i.val = [a.val,b.val,c.val,d.val] ∧
        Agrees t (frame (p a) (p b) (p c) (p d))

theorem source_iff (m : RawMolecule) (well : m.WellFormed) (exact : m.WrittenNeighborExact)
    (p : Fin m.withExplicitHydrogens.atomCount → V) :
    (∃ cs, compile? m.withExplicitHydrogens = some cs ∧ ∀ c ∈ cs, c.Holds p) ↔ SourceHolds m p := by
  rw [compile_iff]
  exact transport m well exact (fun t l =>
    ∃ a b c d : Fin m.withExplicitHydrogens.atomCount,
      l = [a.val,b.val,c.val,d.val] ∧ Agrees t (frame (p a) (p b) (p c) (p d)))

theorem certified_iff (cert : CertifiedChemistryNormalizationResult)
    (p : Fin cert.result.parsed.withExplicitHydrogens.atomCount → V) :
    (∃ cs, compile? cert.result.parsed.withExplicitHydrogens = some cs ∧
      ∀ c ∈ cs, c.Holds p) ↔ SourceHolds cert.result.parsed p :=
  source_iff _ cert.admissible.1 cert.writtenNeighborExact p

/-- Calibrate both signs against the existing rational readback and the
source parity action with the identity ordering. This does not rank ligands. -/
theorem calibrated (t : TetrahedralInputParity) (a b c d : CartesianPoint3) :
    Agrees t (frame a.toRealPoint b.toRealPoint c.toRealPoint d.toRealPoint) ↔
    CertifiedLocalizedCIPInput.descriptorOfOrientedVolume?
      (CartesianPoint3.orientedVolume a b c d) = some (RawMolecule.descriptorOfParity t true) := by
  have e : frame a.toRealPoint b.toRealPoint c.toRealPoint d.toRealPoint =
      CartesianPoint3.toRealTetrahedralGeometry a b c d := by
    apply TetrahedralGeometry.ext
    intro i
    fin_cases i <;> rfl
  rw [e]
  cases t <;> simp [Agrees,CartesianPoint3.orientedVolume_toRealTetrahedralGeometry,
    RawMolecule.descriptorOfParity]

assert_kernel_only old_mark
assert_kernel_only fresh_unmarked
assert_kernel_only transport
assert_kernel_only supports_source
assert_kernel_only source_iff
assert_kernel_only certified_iff
assert_kernel_only calibrated
end TetraStereo.Combinatorics.UniversalStereo.MolFrame
