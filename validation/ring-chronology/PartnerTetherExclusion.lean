import PartnerMarkerCut
import PartnerEntryTrace

namespace PartnerTetherExclusion
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid
open PartnerMarkerCut PartnerCutSpheres PartnerProjectedPaths PartnerRingTopology PartnerDonorBranches
open AuthoritativeCIPMoleculeCursorRanking
open private source children comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private readSide from PartnerComponentTotal
open private donorPath from PartnerHalogenSpheres
open private bound from PartnerRingTopology
open private heavy_side inner from PartnerMarkerCut
open private realStep from TetraStereo.Engine.RingEndocyclicCoreCut

/-- Re-entering a region through an already visited gate would require
a real occurrence of that gate. A duplicate of the gate has no children. -/
theorem avoided_region {m : RawMolecule} (region : Nat → Prop) (gate : Nat)
    (boundary : ∀ e ∈ m.bonds, (region e.source ↔ region e.target) ∨
      (e.source = gate ∧ ¬ region gate) ∨ (e.target = gate ∧ ¬ region gate))
    {t d p} (v : View m t) (deep : AtDepth t d p)
    (outside : ¬ region (source t).atom) (seen : gate ∈ (source t).history)
    (away : (source t).provenance = .realAtom → (source t).atom ≠ gate)
    (head : (source t).history.head? = some (source t).atom) : ¬ region p.atom := by
  induction deep with
  | here => exact outside
  | @down t u d q mem _ ih =>
    obtain ⟨⟨_,_,perm⟩,kids⟩ := view_layout v
    have child := (List.mem_filter.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨_,mem,rfl⟩))).1
    have live : (source t).provenance = .realAtom := by
      cases k : (source t).provenance <;> simp_all [canonicalChildren,CanonicalBranchNode.forcedLeaf]
    have fresh := away live
    have pos := CertifiedOwnerContextRule3Source.canonicalChildren_bondOrder_pos m head child
    have ne : (source t).atom ≠ (source u).atom := by rintro same; simp [same,bondOrder] at pos
    obtain ⟨e,he,linked⟩ := (m.bondOrder_pos_iff_exists_bond ne).mp pos
    have wall := boundary e he
    have safe : ¬region (source u).atom := by
      simp only [RawBond.connects,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at linked
      rcases linked with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at wall <;> grind
    have hist := m.canonicalChildren_history _ _ child
    exact ih (kids u mem) safe (hist ▸ List.mem_cons_of_mem _ seen)
      (fun real eq => real_child_not_mem_history child real (eq ▸ seen)) (by rw [hist]; rfl)

private theorem outside_label (n : Nat) (once high : Bool) {p : CanonicalBranchNode} {lab}
    (outside : ¬Beyond n once high p.atom)
    (read : (molecularGraph n once high).canonicalRule1aLabelAuthoritative? p = some lab) :
    canonicalLabelValue lab ≠ 9 ∧ canonicalLabelValue lab ≠ 35 := by
  let m := molecularGraph n once high
  have no : ¬(m.atomZAt p.atom = 9 ∨ m.atomZAt p.atom = 35) := fun h => outside (marker_inside n once high _ h)
  have ordinary : lab = ⟨m.atomZAt p.atom,1⟩ ∨ lab = ⟨0,1⟩ := by
    cases tag : p.provenance with
    | multipleBondDuplicate k => exact .inl (Option.some.inj (read.symm.trans (PartnerForkLabels.multiple_label _ _ _ _ _ tag)))
    | realAtom => exact .inl (Option.some.inj (read.symm.trans (by simp [canonicalRule1aLabelAuthoritative?,tag,m])))
    | ringDuplicate k => exact .inl (Option.some.inj (read.symm.trans (by simp [canonicalRule1aLabelAuthoritative?,tag,m])))
    | phantom k => exact .inr (Option.some.inj (read.symm.trans (by simp [canonicalRule1aLabelAuthoritative?,tag])))
  rcases ordinary with rfl|rfl
  · simp [canonicalLabelValue,CIPAtomicLabel.effectiveDenominator] at *
    exact ⟨by exact_mod_cast no.1,by exact_mod_cast no.2⟩
  · norm_num [canonicalLabelValue,CIPAtomicLabel.effectiveDenominator]

/-- No entry anywhere in the tether ray's complete Rule 1a table can
carry the rational value of fluorine or bromine, under any projection. -/
theorem tether_excludes (n : Nat) (once high right : Bool) {t}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some t) (core policy)
    {c : Cursor} (walk : RingTwoSidedDonors.follow? (donorPath n right)
      ⟨RingCoreCopies.project core policy t,none⟩ = some c)
    {out} (mem : out ∈ children c.tree) (site : (source out).atom = tether n)
    {f depth back k} (read : readSide (molecularGraph n once high) f depth back out = some k)
    (j : Nat) {addr lab} (hit : (addr,lab) ∈ k.constitutional.rule1a.getD j []) :
    canonicalLabelValue lab ≠ 9 ∧ canonicalLabelValue lab ≠ 35 := by
  have donor := donor_children n once high right
  obtain ⟨c',run,id,v,_⟩ := projected_walk (PartnerRootTotal.admitted ..) (bound n once high) built core policy _ donor.1
  obtain rfl : c' = c := Option.some.inj (run.symm.trans walk)
  obtain ⟨⟨_,_,perm⟩,kids⟩ := view_layout v
  have raw := (List.mem_filter.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨_,mem,rfl⟩))).1
  rw [id] at raw
  obtain ⟨a,_,eq⟩ := List.mem_map.mp (donor.2.mem_iff.mp raw)
  have seen : 0 ∈ (source out).history := by rw [← eq]; simp [realStep]
  obtain ⟨p,deep,observed,_⟩ := PartnerEntryTrace.trace read hit
  apply outside_label n once high _ observed
  apply avoided_region (m := molecularGraph n once high) (Beyond n once high) 0 _ (kids out mem) deep
  · rw [site]; exact outside_tether n once high
  · exact seen
  · rw [site]; dsimp [tether]; omega
  · rw [← eq]; rfl
  · intro e he
    rcases bridge n once high e he with ok|⟨a,_⟩
    · exact .inl ok
    · exact .inr (.inl ⟨a,by
        intro bad
        have old := (heavy_side n once high (a := 0) (by omega)).mp bad
        change 0=1 ∨ 7+4*(n+4) ≤ 0 ∧ _ at old
        omega⟩)

end PartnerTetherExclusion
assert_kernel_only PartnerTetherExclusion.avoided_region
assert_kernel_only PartnerTetherExclusion.tether_excludes
