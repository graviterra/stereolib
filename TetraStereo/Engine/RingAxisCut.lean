import TetraStereo.Engine.RingHydrogenCertificate
import TetraStereo.OneCenter.RawLocalizedOxidoPathInvariant

/-! Locality of exterior ligands at a separating molecular bond. -/
set_option autoImplicit false

namespace TetraStereo.Engine.RingAxisCut
open OneCenter
open RawLocalizedOxidoPathInvariant

/-- The proposed partition is checked against every written bond in either orientation. -/
def crossesOnlyAt (right : List Nat) (p q : Nat) (b : RawBond) : Bool :=
  right.contains b.source == right.contains b.target ||
    (b.source == p && b.target == q) || (b.source == q && b.target == p)

def partition? (m : RawMolecule) (p q : Nat) : Option (List Nat) := do
  let right := m.reachableAvoiding (m.atomCount + 1) p [q] [q]
  guard (!right.contains p && right.contains q && m.bonds.all (crossesOnlyAt right p q))
  return right

private theorem partition_sound {m : RawMolecule} {p q : Nat} {s : List Nat}
    (cut : partition? m p q = some s) :
    p ∉ s ∧ q ∈ s ∧ ∀ b ∈ m.bonds, crossesOnlyAt s p q b = true := by
  unfold partition? at cut
  simp [guard] at cut
  split at cut <;> simp_all

private theorem adjacent {m : RawMolecule} (wf : m.WellFormed)
    {n c : RawMolecule.CanonicalBranchNode} (edge : c ∈ m.canonicalChildren n) :
    ∃ b ∈ m.bonds, (b.source = n.atom ∧ b.target = c.atom) ∨
      (b.source = c.atom ∧ b.target = n.atom) := by
  obtain ⟨copy,mem,rfl⟩ := mem_canonicalChildren_iff_exists edge
  have seed := mem_canonicalSeedCopies_of_mem_childCopies m mem
  have pos := ((RawMolecule.mem_canonicalSeedCopies_iff m n wf copy.1 copy.2).mp seed).1
  exact ((RingHydrogenCertificate.bondOrder_pos_iff m _ _).mp pos).2

/-- Every occurrence on an exterior branch, including a ring duplicate, stays
on the ligand's side. A return to the axis endpoint can only be a forced leaf.
The same statement applies on either side of the stored partition. -/
theorem exterior_local {m : RawMolecule} (wf : m.WellFormed) {p q root ligand : Nat}
    {s : List Nat} (cut : partition? m p q = some s) (endpoint : root = p ∨ root = q)
    (exterior : ligand ≠ root) (same : (ligand ∈ s) ↔ (root ∈ s))
    {n : RawMolecule.CanonicalBranchNode}
    (reach : ReachableCanonical m (RawMolecule.canonicalRoot root ligand) n) :
    ((n.atom ∈ s) ↔ (root ∈ s)) ∧ root ∈ n.history ∧
      (n.forcedLeaf = false → n.atom ≠ root) := by
  obtain ⟨hp,hq,bonds⟩ := partition_sound cut
  induction reach with
  | refl => exact ⟨same,by simp [RawMolecule.canonicalRoot],fun _ => exterior⟩
  | child parent child _ member ih =>
    have real : parent.forcedLeaf = false := by
      cases h : parent.forcedLeaf <;> simp_all [RawMolecule.canonicalChildren]
    obtain ⟨b,hb,ends⟩ := adjacent wf member
    have rule := bonds b hb
    simp only [crossesOnlyAt,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      List.contains_eq_mem] at rule
    have childData := LocalizedGenericMarkedRecalculation.mem_canonicalChildren m parent child member
    refine ⟨?_,childData.1 ▸ List.mem_cons_of_mem _ ih.2.1,?_⟩
    · have ne := ih.2.2 real
      rcases ends with ⟨hs,ht⟩ | ⟨ht,hs⟩ <;> rw [hs,ht] at rule <;>
        rcases rule with (h | ⟨h₁,h₂⟩) | ⟨h₁,h₂⟩ <;>
        rcases endpoint with rfl | rfl <;> simp_all
    · intro h he
      exact childData.2.1 h (he ▸ ih.2.1)

/-- For an actual exterior bond, the checked cut itself supplies the starting
side. No membership assumption about the ligand or its descendants is needed. -/
theorem bonded_exterior_local {m : RawMolecule} (wf : m.WellFormed)
    {p q root partner ligand : Nat} {s : List Nat} (cut : partition? m p q = some s)
    (axis : (root = p ∧ partner = q) ∨ (root = q ∧ partner = p))
    (bonded : 0 < m.bondOrder root ligand) (outside : ligand ≠ partner)
    {n : RawMolecule.CanonicalBranchNode}
    (reach : ReachableCanonical m (RawMolecule.canonicalRoot root ligand) n) :
    ((n.atom ∈ s) ↔ (root ∈ s)) ∧ (n.forcedLeaf = false → n.atom ≠ root) := by
  obtain ⟨distinct,b,hb,ends⟩ := (RingHydrogenCertificate.bondOrder_pos_iff m _ _).mp bonded
  obtain ⟨hp,hq,bonds⟩ := partition_sound cut
  have rule := bonds b hb
  simp only [crossesOnlyAt,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    List.contains_eq_mem] at rule
  have same : (ligand ∈ s) ↔ (root ∈ s) := by
    rcases ends with ⟨hs,ht⟩ | ⟨ht,hs⟩ <;> rw [hs,ht] at rule <;>
      rcases rule with (h | ⟨h₁,h₂⟩) | ⟨h₁,h₂⟩ <;>
      rcases axis with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all
  have localFact := exterior_local wf cut (axis.imp And.left And.left) distinct.symm same reach
  exact ⟨localFact.1,localFact.2.2⟩

end TetraStereo.Engine.RingAxisCut

assert_kernel_only TetraStereo.Engine.RingAxisCut.exterior_local
assert_kernel_only TetraStereo.Engine.RingAxisCut.bonded_exterior_local
