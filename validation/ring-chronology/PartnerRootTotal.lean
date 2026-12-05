import PartnerFarOrder
import TetraStereo.Engine.RingArmPathDomain
import TetraStereo.Engine.RingOccurrenceTreeAgreement

/-! Total construction of the production's represented-distance source tree
on the entire shared-donor ring family. -/
namespace PartnerRootTotal
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open PartnerRingTopology PartnerDepth.Molecules PartnerHydrogenInventory PartnerForkLabels
open AuthoritativeCIPMoleculeCursorRanking AuthoritativeCIPCursorSupport
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private good from PartnerForkLabels
open private single from PartnerRingTopology
open private used_formula coreDegree written_blocks endBlocks Block.specs from PartnerHydrogenInventory
open private carbon endAtom from PartnerDepth
open private total_after_expansion from PartnerDonorBranches
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private compiled from TetraStereo.Engine.RingOccurrenceTreeAgreement
open private mapM_exists_all_complete from TetraStereo.OneCenter.CIPAuthoritativeBranchDiscoveryTotality

private def keys (s : Segment) := s.bonds.map RawBond.edgeKey

private theorem key_layout (s : Segment) (entry : s.entry < s.lo)
    (cap : ∀ c, s.cap = some c → c < s.lo) :
    keys s = (s.entry,s.lo) :: ((List.range' s.lo s.steps).map fun i => (i,i+1)) ++
      s.cap.toList.map (fun c => (c,s.lo+s.steps)) := by
  cases s with
  | mk p lo k stop =>
    cases stop <;> simp_all [keys,Segment.bonds,single,RawBond.edgeKey,List.map_map,Function.comp_def] <;> omega

private theorem unique_keys (s : Segment) (pos : 0 < s.steps) (entry : s.entry < s.lo)
    (cap : ∀ c, s.cap = some c → c < s.lo) : (keys s).Nodup := by
  rw [key_layout s entry cap]
  have run := (List.nodup_range' (s := s.lo) (n := s.steps) 1).map
    (f := fun i => (i,i+1)) (fun _ _ h => congrArg Prod.fst h)
  cases stop : s.cap with
  | none => simp [run,List.mem_range'_1]; omega
  | some c =>
    have bound := cap c stop
    simp [run,List.nodup_append,List.mem_range'_1]
    all_goals grind

private theorem limits (s : Segment) (entry : s.entry < s.lo) (cap : ∀ c, s.cap = some c → c < s.lo)
    (e : Nat × Nat) (mem : e ∈ keys s) : s.lo ≤ e.2 ∧ e.2 ≤ s.lo+s.steps := by
  rw [key_layout s entry cap] at mem
  cases stop : s.cap <;> simp [stop,List.mem_range'_1] at mem <;> grind

private theorem bounds_in (n : Nat) (s : Segment) (mem : s ∈ segments n) :
    5 ≤ s.lo ∧ 0 < s.steps ∧ s.entry < s.lo ∧ ∀ c, s.cap = some c → c < s.lo := by
  simp [segments] at mem
  rcases mem with h|h|h|h|h|h|h|h <;> subst s <;> simp <;> omega

/-- No two records encode the same unordered heavy bond. The maximum
endpoint separates the eight segments. Within a capped segment the
closing bond can share a maximum with the last path bond, but their
smaller endpoints lie on opposite sides of the segment start. -/
theorem skeleton_unique (n : Nat) (once high : Bool) : (skeleton n once high).BondRecordsUnique := by
  have intervals : (segments n).Pairwise (fun s t => s.lo+s.steps < t.lo) := by
    simp [segments]; omega
  have flat : ((segments n).flatMap keys).Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro s hs
      have h := bounds_in n s hs
      exact unique_keys _ h.2.1 h.2.2.1 h.2.2.2
    · apply intervals.imp_of_mem
      intro s t hs ht apart
      have bs := bounds_in n s hs
      have bt := bounds_in n t ht
      intro e es et
      have left := limits s bs.2.2.1 bs.2.2.2 e es
      have right := limits t bt.2.2.1 bt.2.2.2 e et
      omega
  have low (x : Nat × Nat) (mx : x.2 < 5) : x ∉ (segments n).flatMap keys := by
    intro mem
    obtain ⟨s,hs,he⟩ := List.mem_flatMap.mp mem
    have b := bounds_in n s hs
    have l := limits s b.2.2.1 b.2.2.2 x he
    omega
  unfold BondRecordsUnique
  rw [heavy_bonds,List.map_append,List.map_flatMap]
  change (([(0,1),(3,4)] : List (Nat × Nat)) ++ (segments n).flatMap keys).Nodup
  simp [flat,low (0,1) (by decide),low (3,4) (by decide)]

/-- Explicit hydrogen expansion preserves the physical bond inventory even for
an input with no stored neighbour-order certificate. -/
theorem expansion_admissible (m : RawMolecule) (h : m.Admissible) :
    m.withExplicitHydrogens.Admissible := by
  unfold withExplicitHydrogens
  apply (withExactWrittenNeighbors_admissible_iff _).mpr
  apply fold_withExplicitHydrogensStep_preserves_admissible m _ _
    (fun _ member => List.mem_range.mp member) (initialHydrogenExpansionState_shapeInvariant m)
  refine ⟨?_, h.2⟩
  intro b hb
  simpa [BondEndpointsOK] using h.1 b hb

theorem admitted (n : Nat) (once high : Bool) : (molecularGraph n once high).Admissible :=
  expansion_admissible _ ⟨good n once high,skeleton_unique ..⟩

private theorem atom_policy (n : Nat) (once high : Bool) (a : AtomSpec)
    (ha : a ∈ (skeleton n once high).atoms) :
    (a.explicitHydrogens? = none ∨ a.explicitHydrogens? = some 0) ∧ ∀ w ∈ defaultValences a, w ≤ 4 := by
  rw [written_blocks] at ha
  obtain ⟨r,hr,eq⟩ := List.mem_flatMap.mp ha
  rw [List.eq_of_mem_replicate eq]
  have allRows : ∀ r ∈ blocks n once high,
      (r.atom.explicitHydrogens? = none ∨ r.atom.explicitHydrogens? = some 0) ∧
        ∀ w ∈ defaultValences r.atom, w ≤ 4 := by
    cases once <;> cases high <;>
      simp [blocks,endBlocks,carbon,endAtom,AtomSpec.aliphatic,defaultValences,elementDefaultValences]
  exact allRows _ hr

/-- The aggregate incident order is at most four at every physical
expanded atom, including the two trivalent charged carbons. -/
theorem valence_bound (n : Nat) (once high : Bool) (v : Nat) (inside : v < (molecularGraph n once high).atomCount) :
    (molecularGraph n once high).incidentBondOrderSum v ≤ 4 := by
  let raw := skeleton n once high
  by_cases original : v < raw.atomCount
  · change raw.withExplicitHydrogens.incidentBondOrderSum v ≤ 4
    rw [total_after_expansion raw v original]
    have used : raw.incidentBondOrderSum v ≤ 4 := by
      rw [used_formula]
      simp only [writtenValence,coreDegree]; split_ifs <;> omega
    obtain ⟨a,ha⟩ := listGet?_exists_of_lt raw.atoms v original
    have look : raw.atomAt? v = some a := ha
    obtain ⟨inline,defaults⟩ := atom_policy n once high a (listGet?_eq_some_implies_mem _ _ _ ha)
    rcases inline with no|zero
    · simp only [hydrogenCountAt,look,no]
      split
      next w found =>
        have wh := defaults w (List.mem_of_find?_eq_some found)
        omega
      next => omega
    · simpa [hydrogenCountAt,look,zero] using used
  · let st := (List.range raw.atomCount).foldl (withExplicitHydrogensStep raw) (initialHydrogenExpansionState raw)
    have hlook := RawExpandedIntakeConstruction.atomAt?_eq_hydrogen_of_atomCount_le raw v (by omega) inside
    have look : st.toRawMolecule.atomAt? v = some (.aliphatic .H) := by
      simpa only [atomAt?,withExplicitHydrogens_atoms_eq_fold,st] using hlook
    have one := ((RawHydrogenExpansionClosure.withExplicitHydrogens_materializedValenceInvariant raw
      (good n once high)).freshAtom v _ (by omega) look).2
    change raw.withExplicitHydrogens.incidentBondOrderSum v ≤ 4
    simp only [incidentBondOrderSum,withExplicitHydrogens_bonds_eq_fold] at one ⊢
    omega

theorem supported (n : Nat) (once high : Bool) : MancudeRule1aSupported (molecularGraph n once high) := by
  intro a b
  simp [mancudeRule1aLabelAuthoritative?,no_resonance_edges,containsUndirectedEdge]

theorem children_bound (n : Nat) (once high : Bool) {root : Nat} (inside : root < (molecularGraph n once high).atomCount)
    (p : CanonicalBranchNode) (gen : CanonicalCenterTreeNode (molecularGraph n once high) root p) :
    ((molecularGraph n once high).canonicalChildren p).length ≤ 4 := by
  let m := molecularGraph n once high
  have ok := admitted n once high
  have v := CertifiedOwnerContextRule3Source.generated_node_atom_lt m ok.1 inside gen
  have w := AuthoritativeCIPValenceBondingNumber.canonicalChildCopies_length_le_incidentBondOrderSum m p
    gen.history_head ok.1 ok.2
  have weight := valence_bound n once high p.atom v
  dsimp only [m] at w
  unfold canonicalChildren
  split <;> simp only [List.length_map,List.length_nil] <;> omega

/-- The authoritative sorted root tree exists for every physical choice
of root, on both written scaffolds and at every natural length. -/
theorem comparison_root (n : Nat) (once high : Bool) (root : Nat)
    (inside : root < (molecularGraph n once high).atomCount) :
    ∃ t, comparisonRoot? (molecularGraph n once high) root = some t := by
  let m := molecularGraph n once high
  let p := canonicalCenterRoot root
  have rootGen : CanonicalCenterTreeNode m root p := .root
  have width : CanonicalCenterBondingNumberSix m root := by
    intro q hq
    have bound := children_bound _ _ _ inside q hq
    change (m.canonicalChildren q).length ≤ 4 at bound
    cases canonicalOriginalParent? q <;> simp <;> omega
  have labels := supported n once high
  obtain ⟨lab,hl⟩ := canonicalRule1aLabelAuthoritative?_exists m labels p
  obtain ⟨dist,hd⟩ := RingArmPathDomain.represented_total rootGen
  obtain ⟨rk,hr,hc⟩ : ∃ k, m.canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation p true = some k ∧
      k.complete = true := by simp [canonicalRootKeyAuthoritativeWithRule1b?,hl,hd]
  have built : ∃ k, m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation
      (m.atomCount+2) p = some k ∧ k.complete = true := by
    by_cases term : m.canonicalTerminal p = true
    · exact ⟨rk,by simpa [buildCanonicalBranchKeyAuthoritativeWithRule1b,term] using hr,hc⟩
    have fit : ¬ authoritativeChildSlots < (m.canonicalChildren p).length := by
      have w := children_bound _ _ _ inside p rootGen
      change (m.canonicalChildren p).length ≤ 4 at w
      unfold authoritativeChildSlots; omega
    obtain ⟨ks,hks,all⟩ := mapM_exists_all_complete
      (m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation (m.atomCount+1))
      (m.canonicalChildren p) (fun q hq =>
        RingArmPathDomain.complete_descendant inside (admitted n once high).1 width labels _ (fun _ g => RingArmPathDomain.represented_total g)
          _ ⟨_,rootGen,hq⟩ (by dsimp only [m]; omega))
    obtain ⟨sorted,hs⟩ := sortCanonicalKeys?_exists_of_all_complete ks all
    have yes := (sortCanonicalKeys?_perm _ _ hs).all_eq (f := fun k => k.complete)
    exact ⟨assembleCanonicalBranchKey rk sorted,by
      rw [buildCanonicalBranchKeyAuthoritativeWithRule1b]
      simp [term,fit,hks,hs,yes,all,hr],hc⟩
  obtain ⟨key,hk,done⟩ := built
  obtain ⟨t,tree,_⟩ := compiled m (fun _ _ => ()) _ _ _ _ hk
  dsimp only [m,p] at hk
  exact ⟨t,by simpa [comparisonRoot?,hk,done] using tree⟩

end PartnerRootTotal
assert_kernel_only PartnerRootTotal.admitted
assert_kernel_only PartnerRootTotal.valence_bound
assert_kernel_only PartnerRootTotal.comparison_root
