import TetraStereo.Examples.CumuleneRingDonorTrees
import TetraStereo.Engine.RingSourceTreeTransport
import TetraStereo.OneCenter.CIPAuthoritativeBranchDiscoveryTotality

/-! The second source-tree compiler requests represented-atom observations
and sorts every child list. Establish its success on the same raw inputs. -/
namespace TetraStereo.Examples.CumuleneRingFamily.RawTrees
set_option autoImplicit false
open OneCenter Engine RawMolecule AuthoritativeCIPMoleculeCursorRanking
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private row seeds axis_row terminal_row far_row methyl_row donor_row fork_row stem_row alkyl_tip_row branch_row ethyl_row
  pathRow shared firstH startJunction endJunction full_row successors incident from TetraStereo.Examples.CumuleneRingRawTrees
open private r start carbonCount carbonSpec fork TetraStereo.Examples.CumuleneRingFamily.donor from TetraStereo.Examples.CumuleneRingFamily
open private head_hydrogen one_seed two_seeds from TetraStereo.Examples.CumuleneRingAxis
open private paired_h_row from TetraStereo.Examples.CumuleneRingReturn
open private endH endH_row from TetraStereo.Examples.CumuleneRingPendant

private def doubleCount (bs : List (Nat × ParsedBondKind)) :=
  (bs.filter fun b => b.2.order == 2).length

private def expected (k v : Nat) := if v=0 ∨ v=far k then 1 else if v < far k then 2 else 0

private def RowOK (k v : Nat) := ((row k v).flatMap seeds).length ≤ 4 ∧ doubleCount (row k v) = expected k v

private theorem sat_row (k v : Nat) (outside : far k < v) (ns : List Nat) (rowEq : row k v = ns.map (·,ParsedBondKind.single))
    (width : ns.length ≤ 4) : RowOK k v := by
  have go (xs : List Nat) : ((xs.map (·,ParsedBondKind.single)).flatMap seeds).length = xs.length ∧
      doubleCount (xs.map (·,ParsedBondKind.single)) = 0 := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      rcases ih with ⟨h₁,h₂⟩
      simp [doubleCount,ParsedBondKind.order,one_seed,h₁] at h₂ ⊢
  have ⟨w,b⟩ := go ns
  simp [RowOK,rowEq,w,b,width,expected,show v ≠ 0 by omega,show v ≠ far k by omega,show ¬v < far k by omega]

private theorem all_rows (k v : Nat) (hv : v < (molecule k).atomCount) : RowOK k v := by
  by_cases zero : v=0
  · subst v; simp [RowOK,terminal_row,one_seed,two_seeds,doubleCount,expected,ParsedBondKind.order]
  by_cases mid : v<far k
  · have ar := axis_row k v (by omega) mid
    simp [RowOK,ar,two_seeds,doubleCount,expected,zero,mid,show v ≠ far k by omega,ParsedBondKind.order]
  by_cases endC : v=far k
  · subst v; simp [RowOK,far_row,one_seed,two_seeds,doubleCount,expected,ParsedBondKind.order]
  have outside : far k<v := by omega
  have sat (ns : List (Nat × ParsedBondKind)) (hr : row k v=ns) (hlen : ns.length ≤ 4)
      (allSingle : ∀ e ∈ ns, e.2 = .single) : RowOK k v := by
    apply sat_row k v outside (ns.map Prod.fst) _ (by simpa using hlen)
    rw [hr,List.map_map]
    conv_lhs => rw [← List.map_id ns]
    apply List.map_congr_left
    intro e he
    exact Prod.ext rfl (allSingle e he)
  by_cases h₀ : v < start k 0
  · have cases : v=far k+1 ∨ v=shared k ∨ v=fork k := by
      simp [start,far,shared,TetraStereo.Examples.CumuleneRingFamily.donor,fork] at h₀ outside ⊢; omega
    rcases cases with rfl | rfl | rfl
    · apply sat _ (methyl_row k) <;> simp +contextual
    · apply sat _ (donor_row k) <;> simp +contextual
    · apply sat _ (fork_row k) <;> simp +contextual
  by_cases arms : v < start k 4
  · have choose : ∃ i < 4, ∃ j < k+3, v=start k i+j := by
      have step (i : Nat) : start k (i+1) = start k i+(k+3) := by simp [start,r,Nat.succ_mul]; omega
      by_cases h : v < start k 1
      · exact ⟨0,by decide,v-start k 0,by have hstep : start k 1 = _ := step 0; omega,by omega⟩
      by_cases g : v < start k 2
      · exact ⟨1,by decide,v-start k 1,by have hstep : start k 2 = _ := step 1; omega,by omega⟩
      by_cases f : v < start k 3
      · exact ⟨2,by decide,v-start k 2,by have hstep : start k 3 = _ := step 2; omega,by omega⟩
      · exact ⟨3,by decide,v-start k 3,by have hstep : start k 4 = _ := step 3; omega,by omega⟩
    obtain ⟨i,hi,j,hj,eq⟩ := choose
    by_cases tip : i=3 ∧ j=k+2
    · have id : v=start k 4-1 := by rw [eq,tip.1,tip.2]; simp [start,r]; omega
      rw [id] at sat; rw [id]
      apply sat _ (alkyl_tip_row k) <;> simp +contextual
    · rw [eq] at sat; rw [eq]
      apply sat _ (stem_row k i j hi hj (by tauto)) <;> simp +contextual [pathRow]
  by_cases bare : v < start k 4+k
  · have eq : v=start k 4+(v-start k 4) := by omega
    have hr := branch_row k (v-start k 4) (by omega)
    dsimp only at hr
    rw [← eq] at hr
    apply sat _ hr <;> simp +contextual
  by_cases c : v < carbonCount k
  · have choice : v=start k 4+k ∨ v=start k 4+k+1 := by simp [carbonCount] at c; omega
    rcases choice with rfl | rfl
    · apply sat _ (ethyl_row k).1 <;> simp +contextual
    · apply sat _ (ethyl_row k).2 <;> simp +contextual
  by_cases head : v < carbonCount k+5
  · have eq : v=carbonCount k+(v-carbonCount k) := by omega
    have hr := head_hydrogen k (v-carbonCount k) (by omega)
    rw [← eq] at hr
    apply sat _ hr <;> simp +contextual
  by_cases paired : v < endH k
  · let q := v-(carbonCount k+5)
    let u := start k 0+q/2
    have hi : u < start k 4 := by dsimp [u,q]; simp [endH,start,carbonCount,r] at *; omega
    have hr := paired_h_row k u (q%2) (by simp [u]) hi (by omega)
    have eq : firstH k u+q%2=v := by simp [firstH,u,q]; omega
    rw [eq] at hr
    apply sat _ hr <;> simp +contextual
  · have eq : endH k+(v-endH k)=v := by omega
    have hi : v-endH k < 6 := by rw [atom_count] at hv; simp [endH,carbonCount,start,r]; omega
    have hr := endH_row k (v-endH k) hi
    rw [eq] at hr
    apply sat _ hr <;> simp +contextual

private theorem count_from_row (k v : Nat) : (molecule k).incidentDoubleBondCount v = doubleCount (row k v) := by
  rw [← full_row]
  unfold incidentDoubleBondCount doubleCount
  generalize (molecule k).bonds = bs
  induction bs with
  | nil => rfl
  | cons e bs ih =>
    by_cases s : e.source = v <;> by_cases t : e.target = v <;> cases h : e.kind.order == 2 <;>
      simp [incident,s,t,h,beq_iff_eq] at ih ⊢ <;> omega

private theorem nonnegative (k v : Nat) (s : AtomSpec) (h : (molecule k).atomAt? v = some s) : 0 ≤ s.charge := by
  have mem := listGet?_eq_some_implies_mem (molecule k).atoms v s h
  simp [molecule] at mem
  rcases mem with ⟨i,_,rfl⟩ | mem
  · unfold carbonSpec; split <;> (try split) <;> decide
  · rw [mem.2]; decide

private theorem candidate (k v : Nat) (hv : v < (molecule k).atomCount)
    (h : (molecule k).localizedMancudeVertex v) : v=0 ∨ v=far k := by
  by_contra bad
  rw [localizedMancudeVertex,count_from_row,(all_rows k v hv).2] at h
  cases a : (molecule k).atomAt? v with
  | none => by_cases b : v < far k <;> simp [expected,b,bad,a] at h
  | some s =>
    have nn := nonnegative k v s a
    by_cases b : v < far k <;> simp [expected,b,bad,a,show ¬s.charge<0 by omega] at h

private theorem no_mancude (k : Nat) : (molecule k).localizedMancudeEdges = [] := by
  suffices (molecule k).localizedMancudeCandidateEdges = [] by simp [localizedMancudeEdges,this]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨b,hb,hh⟩ := List.mem_filterMap.mp he
  change (if _ then some _ else none) = some e at hh
  split at hh
  · rename_i test
    simp only [Bool.and_eq_true] at test
    obtain ⟨u,v,ne⟩ := (wellFormed k) b hb
    have a := candidate k b.source u test.1.2
    have z := candidate k b.target v test.2
    have no : (far k,b.kind) ∉ row k 0 := by
      simp [terminal_row,start,far,r]; omega
    apply no
    rw [← full_row]
    apply List.mem_filterMap.mpr
    refine ⟨b,hb,?_⟩
    rcases a with a | a <;> rcases z with z | z <;> simp [incident,a,z,far] at *
  · contradiction

private theorem support (k : Nat) (n : CanonicalBranchNode) :
    ∃ z, (molecule k).canonicalRule1aLabelAuthoritative? n = some z := by
  cases h : n.provenance <;>
    simp [canonicalRule1aLabelAuthoritative?,mancudeRule1aLabelAuthoritative?,no_mancude,containsUndirectedEdge,h]

private theorem root_key (k p : Nat) (n : CanonicalBranchNode) (gen : CanonicalCenterTreeNode (molecule k) p n)
    (complete : Bool) : ∃ key, (molecule k).canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation n complete =
      some key ∧ key.complete = complete := by
  obtain ⟨z,hz⟩ := support k n
  have head := gen.history_head
  have mem : n.atom ∈ n.history := List.mem_of_head?_eq_some head
  obtain ⟨i,hi⟩ := firstNatIndex?_eq_some_of_mem n.atom n.history.reverse (List.mem_reverse.mpr mem)
  cases tag : n.provenance <;> simp [canonicalRootKeyAuthoritativeWithRule1b?,hz,representedRule1bObservation,
      Rule1bRepresentedAtomObservation.canonicalRepresentedSphere?,hi,tag]

open private RawMolecule.mapM_exists_all_complete from TetraStereo.OneCenter.CIPAuthoritativeBranchDiscoveryTotality

private theorem compile (k p d : Nat) (hp : p < (molecule k).atomCount) (n : CanonicalBranchNode)
    (gen : CanonicalCenterTreeNode (molecule k) p n) (room : (molecule k).atomCount < d+n.history.length) :
    ∃ key, (molecule k).buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation d n = some key ∧ key.complete := by
  induction d generalizing n with
  | zero =>
    have term : (molecule k).canonicalTerminal n := by
      cases tag : n.provenance with
      | realAtom => have := gen.real_history_length_le_atomCount hp (wellFormed k) tag; omega
      | _ => simp [canonicalTerminal,CanonicalBranchNode.forcedLeaf,tag]
    simpa [buildCanonicalBranchKeyAuthoritativeWithRule1b,term] using root_key k p n gen true
  | succ d ih =>
    by_cases term : (molecule k).canonicalTerminal n
    · simpa [buildCanonicalBranchKeyAuthoritativeWithRule1b,term] using root_key k p n gen true
    have hv : n.atom < (molecule k).atomCount := by
      cases gen with
      | root => exact hp
      | child g member => exact child_atom_lt_atomCount (wellFormed k) member
    have width : ¬authoritativeChildSlots < ((molecule k).canonicalChildren n).length := by
      have bound := (all_rows k n.atom hv).1
      rw [children_eq]
      unfold successors authoritativeChildSlots
      split
      · decide
      · rw [List.length_map]
        have w := List.length_erase_le (l := (row k n.atom).flatMap seeds) (a := (n.parent,0))
        omega
    obtain ⟨ks,hks,ok⟩ := RawMolecule.mapM_exists_all_complete
      ((molecule k).buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation d)
      ((molecule k).canonicalChildren n) (fun c hc => ih c (.child gen hc) (by
        have := child_history_length hc; omega))
    obtain ⟨ss,hs⟩ := sortCanonicalKeys?_exists_of_all_complete ks ok
    have sc : ss.all (·.complete) := by rw [(sortCanonicalKeys?_perm _ _ hs).all_eq]; exact ok
    obtain ⟨rk,hr,rc⟩ := root_key k p n gen (ss.all (·.complete))
    exact ⟨assembleCanonicalBranchKey rk ss,by simp [buildCanonicalBranchKeyAuthoritativeWithRule1b,term,width,hks,hs,hr],
      by simp [assembleCanonicalBranchKey,rc,sc]⟩

open private RingAlkeneAuxiliary.comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
/-- At every root the priority-sorted source compiler succeeds. Its result
and the independently unfolded physical skeleton agree for every recursive
multiset observation on full occurrence records. -/
theorem sorted_raw_tree (k p : Nat) (hp : p < (molecule k).atomCount) :
    ∃ t, RingAlkeneAuxiliary.comparisonRoot? (molecule k) p = some t ∧
      ∀ {α : Type} (f : CanonicalBranchNode → Multiset α → α),
        RingOccurrenceTreeAgreement.evaluate f t = RingOccurrenceTreeAgreement.evaluate f
          (unfoldRows k ((molecule k).atomCount+2) (canonicalCenterRoot p)) := by
  obtain ⟨key,hk,ok⟩ := compile k p ((molecule k).atomCount+2) hp _ .root (by simp [canonicalCenterRoot])
  obtain ⟨t,ht,agree⟩ := RingOccurrenceTreeAgreement.source_tree_agreement _ _ _ _ _ _ hk (raw_tree_eq_unfoldRows k p hp)
  exact ⟨t,by simp [RingAlkeneAuxiliary.comparisonRoot?,hk,ok,ht],@agree⟩

open private RingAlkeneAuxiliary.incidentAt? RingAlkeneAuxiliary.forwardTree RingAlkeneAuxiliary.forwardForest
  from TetraStereo.Engine.RingAlkeneAuxiliary
open private path from TetraStereo.Examples.CumuleneRingFamily
open private core physicalOnce from TetraStereo.Examples.CumuleneRingAxis
open RingOccurrenceTreeAgreement (evaluate evaluateForest)
open RingSourceTreeTransport (RelatedList)

def sortedDonorTrees? (k i : Nat) (s : RingCoreCopies.Edges) : Option (List CanonicalSourceTree) := do
  let root ← RingAlkeneAuxiliary.comparisonRoot? (molecule k) 0
  RingAlkeneAuxiliary.incidentAt? (path k i ++ [shared k]) none
    (RingCoreCopies.project (core k) (physicalOnce k s) root)

/-- Local sorting may reorder the four results and their siblings. Every full
source occurrence, parent, history and provenance in the four rays survives. -/
theorem donor_tree_transport (k i : Nat) (s : RingCoreCopies.Edges) (xs : List CanonicalSourceTree)
    (raw : rawDonorTrees? k i s = some xs) :
    ∃ ys, sortedDonorTrees? k i s = some ys ∧ RelatedList xs ys := by
  have hp : 0 < (molecule k).atomCount := by rw [atom_count]; omega
  obtain ⟨t,ht,agree⟩ := sorted_raw_tree k 0 hp
  have related := RingSourceTreeTransport.project_related _ _ (core k) (physicalOnce k s) (fun f => (agree f).symm)
  unfold rawDonorTrees? at raw
  rw [raw_tree_eq_unfoldRows k 0 hp] at raw
  obtain ⟨ys,read,matched⟩ := RingSourceTreeTransport.incident_related (b := none) (c := none)
    (path k i ++ [shared k]) related List.Perm.nil raw
  exact ⟨ys,by simpa [sortedDonorTrees?,ht] using read,matched⟩

private def atomicStep {α : Type} (k : Nat) (f : Nat → Multiset α → α) (n : CanonicalBranchNode) :=
  f ((molecule k).atomZAt n.atom)

mutual
  private theorem read_fold {α : Type} (k : Nat) (f : Nat → Multiset α → α) (t : CanonicalSourceTree) :
      evaluate (atomicStep k f) t = foldShape f (atomicTree (molecule k) (RingAlkeneAuxiliary.forwardTree t)) := by
    cases t with
    | node p cs =>
      simp only [RingAlkeneAuxiliary.forwardTree,atomicTree,foldShape,List.map_map,evaluate,atomicStep]
      exact congrArg (fun xs : List α => f ((molecule k).atomZAt p.atom) xs) (read_forest k f cs)
  private theorem read_forest {α : Type} (k : Nat) (f : Nat → Multiset α → α) (cs : CanonicalSourceForest) :
      evaluateForest (atomicStep k f) cs =
        (RingAlkeneAuxiliary.forwardForest cs).map (foldShape f ∘ atomicTree (molecule k)) := by
    cases cs with
    | nil => rfl
    | cons t cs => simp [evaluateForest,RingAlkeneAuxiliary.forwardForest,read_fold k f t,read_forest k f cs]
end

/-- No success, width, labeling or termination hypothesis. Both donor
orientations and every sublist of actual interior bonds are supported.
The sorted reader returns exactly the four symbolic nuclear-charge trees
under every recursive multiset observation. -/
theorem general_sorted_donor_trees (k i : Nat) (s : RingCoreCopies.Edges) (arm : i<2) (sub : s.Sublist (interior k)) :
    let rays := Priority.donorRays ((interior k).map (fun e => !s.contains e))
    ∃ ys, sortedDonorTrees? k i s = some ys ∧ ∀ {α : Type} (f : Nat → Multiset α → α),
      (ys.map (fun t => foldShape f (atomicTree (molecule k) (RingAlkeneAuxiliary.forwardTree t)))).Perm
        ([rays.incoming,rays.outgoing,rays.pendant,.node 1 []].map (foldShape f)) := by
  obtain ⟨back,out,side,h,raw,bt,ot,st,ht⟩ := general_raw_donor_trees k i s arm sub
  obtain ⟨ys,read,matched⟩ := donor_tree_transport k i s _ raw
  refine ⟨ys,read,?_⟩
  intro α f
  have result := (RingSourceTreeTransport.list_observations matched (atomicStep k f)).symm
  have same := fun t => read_fold k f t
  simp only [show evaluate (atomicStep k f) = _ from funext same,List.map_cons,List.map_nil,bt f,ot,st,ht] at result
  exact result

end TetraStereo.Examples.CumuleneRingFamily.RawTrees

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.sorted_raw_tree

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.general_sorted_donor_trees
