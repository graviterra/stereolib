import EndocyclicFreshOrder

/-! Compile the complete represented-distance constitutional key from
the same occurrence tree on which the physical sphere proof was made. -/
namespace OccurrenceNuclearKey
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open OpeningPriorityCertificate AuthoritativeCIPMoleculeCursorRanking
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private RawMolecule.mapM_exists_all_complete from TetraStereo.OneCenter.CIPAuthoritativeBranchDiscoveryTotality
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private forward_children from PartnerNuclearLayers
open private tree_root unpack from TetraStereo.Engine.RingRawForkExchange
open private all_sources from TetraStereo.Engine.RingValenceLeaves
open private stack singleton before project project_mapM assemble_projection from TetraStereo.Engine.RingRationalLigand

/-- The check uses only physical data from the hydrogen-expanded graph. -/
structure Ordinary (m : RawMolecule) : Prop where
  admitted : m.Admissible
  isolated : m.localizedMancudeEdges = []
  width : ∀ i < m.atomCount, m.incidentBondOrderSum i ≤ authoritativeChildSlots

private theorem headKey {m : RawMolecule} (domain : Ordinary m) {n : CanonicalBranchNode}
    (head : n.history.head? = some n.atom) (realID : ∀ j, n.provenance ≠ .phantom j) (flag : Bool) :
    ∃ k, m.canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation n flag = some k ∧
      k.complete = flag ∧ project k = singleton (m.atomZAt n.atom) := by
  have tag : m.canonicalRule1aLabelAuthoritative? n = some ⟨m.atomZAt n.atom,1⟩ := by
    cases h : n.provenance <;> simp [canonicalRule1aLabelAuthoritative?,mancudeRule1aLabelAuthoritative?,domain.isolated,containsUndirectedEdge,h]
    exact False.elim (realID _ h)
  obtain ⟨i,hi⟩ := firstNatIndex?_eq_some_of_mem n.atom n.history.reverse
    (List.mem_reverse.mpr (List.mem_of_head?_eq_some head))
  cases kind : n.provenance <;>
    simp [canonicalRootKeyAuthoritativeWithRule1b?,tag,representedRule1bObservation,
      Rule1bRepresentedAtomObservation.canonicalRepresentedSphere?,hi,kind,project,
      mapCanonicalAtomicLayers,mapCanonicalAtomicLayer,canonicalAtomicEntryValue,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator] <;> rfl

private theorem childAt {m : RawMolecule} {d n t u} (tree : RingCoreCopies.occurrenceTree? m (d+1) n = some t)
    (mem : u ∈ children t) : source u ∈ m.canonicalChildren n ∧ RingCoreCopies.occurrenceTree? m d (source u) = some u := by
  obtain ⟨cs,all,eq⟩ := Option.bind_eq_some_iff.mp tree
  rw [← Option.some.inj eq] at mem
  simp only [children,unpack] at mem
  obtain ⟨q,hq,read⟩ := RingRetainedUnitPass.forOutput all mem
  exact ⟨tree_root read ▸ hq,tree_root read ▸ read⟩

/-- The unsorted tree and the sorted authoritative constitutional compiler
have exactly the same addressed Rule 1a table. The compiler succeeds. -/
theorem compile {m : RawMolecule} (domain : Ordinary m) (d : Nat) {n t}
    (head : n.history.head? = some n.atom) (old : n.atom < m.atomCount)
    (id : ∀ j, n.provenance ≠ .phantom j)
    (built : RingCoreCopies.occurrenceTree? m d n = some t) :
    ∃ k, m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation d n = some k ∧
      k.complete = true ∧ project k = nuclear m d (forwardTree t) := by
  have z := tree_root built
  induction d generalizing n t with
  | zero =>
    unfold RingCoreCopies.occurrenceTree? at built
    split at built <;> try contradiction
    rename_i leaf
    cases built
    simpa [buildCanonicalBranchKeyAuthoritativeWithRule1b,leaf,nuclear,forwardTree] using headKey domain head id true
  | succ d ih =>
    have childKeys := all_sources built
    by_cases leaf : m.canonicalTerminal n = true
    · obtain ⟨k,hk,done,rows⟩ := headKey domain head id true
      refine ⟨k,by simpa [buildCanonicalBranchKeyAuthoritativeWithRule1b,leaf] using hk,done,?_⟩
      have empty : m.canonicalChildren n = [] := by
        cases forced : n.forcedLeaf <;> simp_all [canonicalTerminal,canonicalChildren]
      rw [empty] at childKeys
      have sides := List.map_eq_nil_iff.mp childKeys
      obtain ⟨q,cs⟩ := t
      change cs.toList = [] at sides
      change q = n at z
      subst q
      simp only [rows,forwardTree,forward_children,nuclear,sides,List.map_nil]
      rfl
    · let build := m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation d
      have get (u) (mem : u ∈ children t) : ∃ k, build (source u) = some k ∧ k.complete = true ∧
          project k = nuclear m d (forwardTree u) := by
        obtain ⟨member,sub⟩ := childAt built mem
        exact ih (by rw [m.canonicalChildren_history _ _ member]; rfl)
          (child_atom_lt_atomCount domain.admitted.1 member)
          (m.canonicalChildren_provenance_ne_phantom _ _ member) sub (tree_root sub)
      obtain ⟨ks,reads,complete⟩ := RawMolecule.mapM_exists_all_complete (fun u => build (source u)) (children t)
        (fun u hu => by obtain ⟨k,hk,done,_⟩ := get u hu; exact ⟨k,hk,done⟩)
      obtain ⟨sorted,hs⟩ := sortCanonicalKeys?_exists_of_all_complete ks complete
      have comp : sorted.all (·.complete) := by rw [(sortCanonicalKeys?_perm _ _ hs).all_eq]; exact complete
      obtain ⟨k,hk,done,rows⟩ := headKey domain head id (sorted.all (·.complete))
      have vals := project_mapM (g := fun u => some (nuclear m d (forwardTree u))) project reads (by
        intro u mem key keyRead
        obtain ⟨k,run,_,eq⟩ := get u mem
        rw [run] at keyRead
        cases keyRead
        exact congrArg some eq.symm)
      have same : (children t).map (fun u => nuclear m d (forwardTree u)) = ks.map project :=
        Option.some.inj ((List.mapM_pure (m := Option) (l := children t) (f := fun u => nuclear m d (forwardTree u))).symm.trans vals)
      have width := (AuthoritativeCIPValenceBondingNumber.canonicalChildCopies_length_le_incidentBondOrderSum m n head
        domain.admitted.1 domain.admitted.2).trans (domain.width n.atom old)
      have fits : ¬ authoritativeChildSlots < (m.canonicalChildren n).length := by
        unfold canonicalChildren; split <;> simp_all
      have readNodes : (m.canonicalChildren n).mapM build = some ks := by rw [← childKeys,List.mapM_map]; exact reads
      dsimp [build] at readNodes
      refine ⟨assembleCanonicalBranchKey k sorted,by
        simp [buildCanonicalBranchKeyAuthoritativeWithRule1b,leaf,fits,readNodes,hs,hk],
        by simp [assembleCanonicalBranchKey,done,comp],?_⟩
      obtain ⟨q,cs⟩ := t
      change q = n at z
      subst q
      rw [assemble_projection,rows]
      have sortedRows := sorted_projection hs (List.Perm.of_eq same)
      simp only [forwardTree,forward_children,nuclear,List.map_map,stack]
      exact congrArg (fun ts => ([[([],(m.atomZAt n.atom : ℚ))]] : Table) ++ mergeAtomicValueObserved ts) sortedRows.symm

end OccurrenceNuclearKey
assert_kernel_only OccurrenceNuclearKey.compile
