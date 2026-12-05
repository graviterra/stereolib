import PartnerRingTopology

/-! Exact hydrogen ownership in the shared-donor ring family. -/
namespace PartnerHydrogenInventory
open TetraStereo.OneCenter RawMolecule PartnerRingTopology PartnerDepth.Molecules
open private single from PartnerRingTopology
open private carbon endAtom baseAtoms arms first second from PartnerDepth

/-- Fresh indices are allocated consecutively, before processing the next
heavy atom. The written neighbour order may splice these bonds elsewhere. -/
def batch (v base count : Nat) : List RawBond :=
  (List.range count).map fun j => ⟨v,base+j,.single⟩

def emitted (counts : Nat → Nat) : List Nat → Nat → List RawBond
  | [],_ => []
  | v::vs,base => batch v base (counts v) ++ emitted counts vs (base+counts v)

private theorem step_bonds (m : RawMolecule) (st : HydrogenExpansionState) (v : Nat) :
    (m.withExplicitHydrogensStep st v).2.1.Perm (st.2.1 ++ batch v st.1.length (m.hydrogenCountAt v)) := by
  by_cases zero : m.hydrogenCountAt v = 0
  · simp [withExplicitHydrogensStep,zero,batch]
  · simp only [withExplicitHydrogensStep,beq_iff_eq,zero,if_false]
    simpa [batch,List.map_map,Function.comp_def] using
      (spliceHydrogenBondsWithPredecessor_perm (m.introductionPredecessors[v]?) st.2.1 v
        (((List.range (m.hydrogenCountAt v)).map (fun j => st.1.length+j)).map
          (fun t => (⟨v,t,.single⟩ : RawBond))))

private theorem fold_bonds (m : RawMolecule) (vs : List Nat) (st : HydrogenExpansionState) :
    (vs.foldl m.withExplicitHydrogensStep st).2.1.Perm
      (st.2.1 ++ emitted m.hydrogenCountAt vs st.1.length) := by
  induction vs generalizing st with
  | nil => simp [emitted]
  | cons v vs ih =>
    have count : (m.withExplicitHydrogensStep st v).1.length = st.1.length+m.hydrogenCountAt v :=
      RawExpandedIntakeConstruction.expansionStep_atomCount m st v
    have per := ih (m.withExplicitHydrogensStep st v)
    rw [count] at per
    simpa [emitted,List.append_assoc] using per.trans ((step_bonds m st v).append_right _)

/-- Complete multiset of old and generated bonds, with exact owners,
indices, orders and multiplicities, for the production materializer. -/
theorem expansion_bonds (m : RawMolecule) :
    m.withExplicitHydrogens.bonds.Perm
      (m.bonds ++ emitted m.hydrogenCountAt (List.range m.atomCount) m.atomCount) := by
  rw [withExplicitHydrogens_bonds_eq_fold]
  simpa [initialHydrogenExpansionState,atomCount] using
    fold_bonds m (List.range m.atomCount) (initialHydrogenExpansionState m)

def valence (v : Nat) (es : List RawBond) := (es.map (incidentContributionAt v)).sum

private theorem add_valence (v : Nat) (as bs : List RawBond) :
    valence v (as++bs) = valence v as + valence v bs := by simp [valence]

/-- One contribution from each end of a run of consecutive single bonds. -/
private theorem run_valence (v lo steps : Nat) :
    valence v ((List.range' lo steps).map fun i => single i (i+1)) =
      (if lo ≤ v ∧ v < lo+steps then 1 else 0) +
      (if lo < v ∧ v ≤ lo+steps then 1 else 0) := by
  induction steps generalizing lo with
  | zero => simp [valence]; split_ifs <;> omega
  | succ n ih =>
    simp only [List.range'_succ,List.map_cons]
    change incidentContributionAt v (single lo (lo+1)) + valence v _ = _
    rw [ih]
    simp only [incidentContributionAt,single,ParsedBondKind.order,Bool.or_eq_true,beq_iff_eq]
    split_ifs <;> omega

private def degree (s : Segment) (v : Nat) :=
  (if v = s.entry then 1 else 0) + (if s.cap = some v then 1 else 0) +
    (if s.lo ≤ v ∧ v ≤ s.lo+s.steps then
      if v = s.lo+s.steps ∧ s.cap = none then 1 else 2 else 0)

private theorem segment_valence (s : Segment) (v : Nat) (enter : s.entry < s.lo)
    (close : ∀ a, s.cap = some a → a < s.lo) : valence v s.bonds = degree s v := by
  cases s with
  | mk p lo k cap =>
    cases cap <;> simp only [Segment.bonds,List.cons_append] <;>
      change incidentContributionAt v (single p lo) + valence v (_ ++ _) = _ <;>
      rw [add_valence,run_valence] <;>
      simp_all [degree,valence,single,incidentContributionAt,ParsedBondKind.order] <;>
      split_ifs <;> omega


private def coreDegree (once : Bool) (v : Nat) :=
  if v = 2 then 3 else if 3 ≤ v ∧ once then 3 else 4

/-- The end of the alkyl side chain and the four halogen tips have one
incident single bond. Oxygen and every internal methylene have two. -/
def writtenValence (n : Nat) (once : Bool) (v : Nat) :=
  let s := 7+4*(n+4)
  let u := s+2*n+6
  if v < 5 then coreDegree once v else if 8*n+35 ≤ v then 0 else
    if v+1=s ∨ v=s+n+1 ∨ v+1=u ∨ v=u+n+1 ∨ v+1=8*n+35 then 1 else 2

private theorem flat_valence (ss : List Segment) (v : Nat)
    (ok : ∀ s ∈ ss, s.entry < s.lo ∧ ∀ a, s.cap = some a → a < s.lo) :
    valence v (ss.flatMap Segment.bonds) = (ss.map (degree · v)).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨enter,close⟩ := ok s (by simp)
    simp only [List.flatMap_cons,add_valence,segment_valence s v enter close,List.map_cons,List.sum_cons]
    rw [ih (fun a ha => ok a (by simp [ha]))]

private theorem used_formula (n : Nat) (once high : Bool) (v : Nat) :
    (skeleton n once high).incidentBondOrderSum v = writtenValence n once v := by
  have ok : ∀ s ∈ segments n, s.entry < s.lo ∧ ∀ a, s.cap = some a → a < s.lo := by
    simp [segments]
    omega
  rw [incidentBondOrderSum_eq_incidentContributionAt_sum,heavy_bonds]
  change valence v (_ ++ _) = _
  rw [add_valence,flat_valence _ _ ok]
  simp only [segments,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  by_cases small : v < 5
  · interval_cases v <;> cases once <;>
      simp (disch := omega) [valence,writtenValence,coreDegree,degree,incidentContributionAt,ParsedBondKind.order] <;> grind
  · have hv : 5 ≤ v := by omega
    have ne (a : Nat) (ha : a < 5) : a ≠ v := by omega
    simp [valence,writtenValence,degree,incidentContributionAt,small,
      ne 0 (by decide),ne 1 (by decide),ne 3 (by decide),ne 4 (by decide)]
    grind (splits := 40)


structure Block where
  count : Nat
  atom : AtomSpec
  hydrogens : Nat
  used : Nat

private def Block.specs (r : Block) := List.replicate r.count r.atom
private def Block.counts (r : Block) := List.replicate r.count r.hydrogens

private def endBlocks (n : Nat) (x y : AtomSpec) : List Block :=
  [⟨n+1,carbon,2,2⟩,⟨1,x,0,1⟩,⟨1,.aliphatic .O,0,2⟩,⟨n+2,carbon,2,2⟩,⟨1,y,0,1⟩]

/-- Atoms in source order. Each block specifies its atom, number of
occurrences and number of newly materialized hydrogens per occurrence. -/
def blocks (n : Nat) (once high : Bool) : List Block :=
  let fork := if once then {carbon with charge := 1,explicitHydrogens? := some 0} else carbon
  [⟨2,carbon,0,4⟩,⟨1,carbon,1,3⟩,⟨2,fork,0,if once then 3 else 4⟩,
   ⟨4*(n+4)+1,carbon,2,2⟩,⟨1,carbon,3,1⟩] ++
   endBlocks n (endAtom high) (endAtom (!high)) ++ endBlocks n (.aliphatic .Cl) (.aliphatic .Cl)

private theorem written_blocks (n : Nat) (once high : Bool) :
    (skeleton n once high).atoms = (blocks n once high).flatMap Block.specs := by
  let k := 4*(n+4)+1
  have base : List.replicate (7+4*(n+4)) carbon =
      carbon::carbon::carbon::carbon::carbon::(List.replicate k carbon ++ [carbon]) := by
    rw [show 7+4*(n+4) = (k+1)+5 by dsimp [k]; omega]
    simp only [List.replicate_succ]
    rw [← List.replicate_succ',List.replicate_succ (n := k)]
  cases once <;> simp [skeleton,blocks,baseAtoms,base,k,endBlocks,Block.specs,arms,first,second,
    List.append_assoc,List.set]

private def fill (a : AtomSpec) (v : Nat) : Nat :=
  match a.explicitHydrogens? with
  | some h => h
  | none => match (defaultValences a).find? (fun x => v ≤ x) with
    | some x => x-v
    | none => 0

private def Fits (used : Nat → Nat) : Nat → List Block → Prop
  | _,[] => True
  | base,r::rs => (∀ j < r.count, fill r.atom (used (base+j)) = r.hydrogens) ∧
      Fits used (base+r.count) rs

private theorem count_blocks (m : RawMolecule) (rs : List Block) (pre : List AtomSpec)
    (written : m.atoms = pre ++ rs.flatMap Block.specs)
    (fit : Fits m.incidentBondOrderSum pre.length rs) :
    (List.range' pre.length (rs.flatMap Block.specs).length).map m.hydrogenCountAt =
      rs.flatMap Block.counts := by
  induction rs generalizing pre with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨here,later⟩ := fit
    have head : (List.range' pre.length r.count).map m.hydrogenCountAt = r.counts := by
      apply List.ext_getElem
      · simp [Block.counts]
      · intro j hj _
        have bound : j < r.count := by simpa using hj
        have look : m.atomAt? (pre.length+j) = some r.atom := by
          simp only [atomAt?,listGet?_eq_getElem?,written,List.flatMap_cons]
          rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left]
          · exact List.getElem?_replicate_of_lt bound
          · simpa [Block.specs] using bound
        simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Block.counts,List.getElem_replicate]
        simpa [hydrogenCountAt,look,fill] using here j bound
    have tail := ih (pre++r.specs) (by simpa [List.append_assoc] using written)
      (by simpa [Block.specs] using later)
    simp only [List.flatMap_cons,List.length_append]
    rw [← List.range'_append_1,List.map_append]
    simp only [Block.specs,List.length_replicate,List.length_append] at tail ⊢
    rw [head,tail]


private def Valences (f : Nat → Nat) : Nat → List Block → Prop
  | _,[] => True
  | base,r::rs => (∀ j < r.count, f (base+j) = r.used) ∧ Valences f (base+r.count) rs

private theorem fits_of_valences (f : Nat → Nat) (rs : List Block) (base : Nat)
    (h : Valences f base rs) (chem : ∀ r ∈ rs, fill r.atom r.used = r.hydrogens) : Fits f base rs := by
  induction rs generalizing base with
  | nil => trivial
  | cons r rs ih =>
    exact ⟨fun j hj => (congrArg (fill r.atom) (h.1 j hj)).trans (chem r (by simp)),
      ih _ h.2 (fun s hs => chem s (List.mem_cons_of_mem _ hs))⟩

set_option maxHeartbeats 700000 in
private theorem family_fits (n : Nat) (once high : Bool) :
    Fits (writtenValence n once) 0 (blocks n once high) := by
  apply fits_of_valences
  · cases once <;> simp only [blocks,endBlocks,List.cons_append,List.nil_append,Valences,and_true] <;>
      split_ands <;> intro j hj <;>
        simp [writtenValence,coreDegree] <;> split_ifs <;> omega
  · cases once <;> cases high <;>
      simp [blocks,endBlocks,fill,endAtom,carbon,AtomSpec.aliphatic,defaultValences,elementDefaultValences]

/-- Actual materializer counts at every source index, for all n. -/
theorem all_counts (n : Nat) (once high : Bool) :
    let m := skeleton n once high
    (List.range m.atomCount).map m.hydrogenCountAt = (blocks n once high).flatMap Block.counts := by
  let m := skeleton n once high
  have fit : Fits m.incidentBondOrderSum 0 (blocks n once high) := by
    rw [show m.incidentBondOrderSum = writtenValence n once from funext (used_formula n once high)]
    exact family_fits ..
  have layout := written_blocks n once high
  have proof := count_blocks m (blocks n once high) [] layout fit
  dsimp only
  rw [List.range_eq_range']
  simpa only [atomCount,layout,List.length_nil] using proof

theorem hydrogen_total (n : Nat) (once high : Bool) :
    ((List.range (skeleton n once high).atomCount).map (skeleton n once high).hydrogenCountAt).sum =
      16*n+50 := by
  rw [all_counts]
  simp [blocks,endBlocks,Block.counts]
  omega

theorem expanded_size (n : Nat) (once high : Bool) :
    (molecularGraph n once high).atomCount = 24*n+85 := by
  rw [molecularGraph,RawExpandedIntakeConstruction.withExplicitHydrogens_atomCount_eq_sum,
    hydrogen_total,(heavy_counts n once high).1]
  omega

end PartnerHydrogenInventory
assert_kernel_only PartnerHydrogenInventory.expansion_bonds
assert_kernel_only PartnerHydrogenInventory.all_counts
assert_kernel_only PartnerHydrogenInventory.expanded_size
