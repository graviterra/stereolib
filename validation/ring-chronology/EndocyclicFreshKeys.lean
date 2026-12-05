import OccurrenceNuclearKey

/-! The actual completed fresh-endpoint comparison used by armKey?.
Neither its success nor its priority order is an input. -/
namespace EndocyclicFreshKeys
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open OpeningPriorityCertificate OccurrenceNuclearKey EndocyclicDoubleReturn MethyleneOpening
open PartnerCorridorOrders PartnerSortedContexts AuthoritativeCIPMoleculeCursorRanking
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private forward_children from PartnerNuclearLayers
open private carbon one methyl extend_head from MethyleneOpening
open private stack project from TetraStereo.Engine.RingRationalLigand
open private childAt from OccurrenceNuclearKey
open private all_sources from TetraStereo.Engine.RingValenceLeaves
open private advance reached_one from TetraStereo.Engine.RingEndocyclicClosure

private theorem next_row {tail : Table} (head : tail.take 1 = carbon) (k : Nat) :
    ((extend (k+1) tail).take 2).length = 2 := by
  change ((stack 6 [extend k tail,one,one]).take (1+1)).length = 2
  rw [stack_take]
  simp only [List.map_cons,List.map_nil,extend_head head]
  decide

/-- Recover the complete production key at a real physical root neighbour. -/
theorem real_arm {m : RawMolecule} (domain : Ordinary m) {root t u}
    (inside : root < m.atomCount) (built : RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot root) = some t)
    (mem : u ∈ children t) (live : (source u).forcedLeaf = false) :
    ∃ k, RingEndocyclicClosure.armKey? m [root] (source u).atom = some k ∧
      project k = nuclear m (m.atomCount+1) (forwardTree u) := by
  obtain ⟨entry,sub⟩ := childAt built mem
  have real := real_of_forcedLeaf_eq_false live
  have history := m.canonicalChildren_history _ _ entry
  have parent := m.canonicalChildren_parent_eq _ _ entry
  have head : (source u).history.head? = some (source u).atom := by rw [history]; rfl
  obtain ⟨key,read,done,rows⟩ := compile domain (m.atomCount+1) head (child_atom_lt_atomCount domain.admitted.1 entry)
    (by simp [real]) sub
  let target := (source u).atom
  have good : ((m.canonicalChildren (canonicalCenterRoot root)).find? (fun n => n.atom == target && !n.forcedLeaf)).isSome :=
    List.find?_isSome.mpr ⟨source u,entry,by simp [target,live]⟩
  obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp good
  have located : RingChemicalPriority.occurrence? m [root,target] = some v := by
    simpa [RingChemicalPriority.occurrence?,advance,inside] using found
  have vl := reached_one located
  have correct : source u = canonicalRoot root target := by
    generalize h : source u = n at real history parent ⊢
    have name : n.atom = target := congrArg CanonicalBranchNode.atom h.symm
    cases n
    simp_all [canonicalCenterRoot,canonicalRoot]
  have atChild : RingChemicalPriority.occurrence? m ([root]++[(source u).atom]) = some (source u) :=
    located.trans (congrArg some (vl.trans correct.symm))
  refine ⟨key,?_,rows⟩
  unfold RingEndocyclicClosure.armKey?
  rw [atChild]
  simp [read,done]

/-- A physically branching child of the fresh root is real. Recover
its exact public arm key, including the sort's complete flag. -/
private theorem root_arm {m : RawMolecule} (domain : Ordinary m) {root t u}
    (inside : root < m.atomCount) (built : RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot root) = some t)
    (mem : u ∈ children t) (branches : (nuclear m 1 (forwardTree u)).length = 2) :
    ∃ k, RingEndocyclicClosure.armKey? m [root] (source u).atom = some k ∧
      project k = nuclear m (m.atomCount+1) (forwardTree u) := by
  obtain ⟨entry,sub⟩ := childAt built mem
  have live : (source u).forcedLeaf = false := by
    cases h : (source u).forcedLeaf
    · rfl
    · have nil := all_sources sub
      rw [LocalizedGenericMarkedRecalculation.canonicalChildren_forcedLeaf _ _ h] at nil
      have ends := List.map_eq_nil_iff.mp nil
      obtain ⟨q,cs⟩ := u
      change cs.toList = [] at ends
      simp only [forwardTree,forward_children,ends,List.map_nil,nuclear] at branches
      change 1 = 2 at branches
      contradiction
  exact real_arm domain inside built mem live

/-- The actual fresh keys exist and compare strictly by Rule 1a. -/
theorem senior {m : RawMolecule} {root} (ad : m.Admissible) (domain : Ordinary m.withExplicitHydrogens)
    (r : Ring m root) (a : AlkylGraphPath.Arm m root) :
    RingEndocyclicClosure.Senior m.withExplicitHydrogens [root] r.first (a.spacers.headD a.tip) := by
  let out := m.withExplicitHydrogens
  have old : root < m.atomCount := listGet?_eq_some_implies_lt _ _ _ r.rootCarbon
  have inside : root < out.atomCount := by dsimp [out]; rw [RawExpandedIntakeConstruction.withExplicitHydrogens_atomCount_eq_sum]; omega
  obtain ⟨t,u,built,um,ua,rx⟩ := EndocyclicDoubleReturn.rows ad r
  obtain ⟨t',v,built',vm,va,shape⟩ := AlkylGraphPath.realized ad old a
  have eq := Option.some.inj (built.symm.trans built')
  subst t'
  obtain ⟨x,hx,px⟩ := root_arm domain inside built um (by rw [rx]; exact next_row (tail := returnTable) rfl r.rest.length)
  have chainRows := AlkylCutLength.rows shape
  have branch : (nuclear out 1 (forwardTree v)).length = 2 := by
    rw [chainRows]
    change ((extend a.spacers.length methyl).take 2).length = 2
    cases a.spacers.length with
    | zero => decide
    | succ k => exact next_row (tail := methyl) rfl k
  obtain ⟨y,hy,py⟩ := root_arm domain inside built vm branch
  refine ⟨x,y,ua ▸ hx,va ▸ hy,?_⟩
  change compareSparseCanonicalLayers compareCIPAtomicLabel x.rule1a y.rule1a = .gt
  rw [← compare_projection]
  change compareTable (project x) (project y) = .gt
  rw [px,py,rx,chainRows]
  change compareTable ((extend r.spacers returnTable).take _) ((extend a.spacers.length methyl).take _) = .gt
  rw [EndocyclicFreshOrder.profiles]
  have nd := (List.nodup_cons.mp a.simple).2
  have sub : a.spacers ++ [a.tip] ⊆ List.range m.atomCount := fun i h =>
    List.mem_range.mpr (listGet?_eq_some_implies_lt _ _ _ (a.carbon i h))
  have bound := (nd.subperm sub).length_le
  change (a.spacers ++ [a.tip]).length ≤ (List.range m.atomCount).length at bound
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_range] at bound
  have expanded : m.atomCount ≤ out.atomCount := by dsimp [out]; rw [RawExpandedIntakeConstruction.withExplicitHydrogens_atomCount_eq_sum]; omega
  change (if out.atomCount+1 ≤ min r.spacers a.spacers.length then Ordering.eq else .gt) = .gt
  rw [if_neg (by simp only [le_min_iff]; omega)]

end EndocyclicFreshKeys
assert_kernel_only EndocyclicFreshKeys.senior
