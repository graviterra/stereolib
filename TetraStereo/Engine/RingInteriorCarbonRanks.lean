import TetraStereo.Engine.RingValenceRankTotal

/-! Physical incidence and raw constitutional ranking on every real carbon
path of a fully written saturated ring graph. -/
namespace TetraStereo.Engine.RingInteriorCarbonRanks
open OneCenter RawMolecule RingDonorCentroid RingAuxiliaryClosureChoice RingRawForkExchange
open private RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children RingAlkeneAuxiliary.coreTree?
  from TetraStereo.Engine.RingAlkeneAuxiliary
open private RingAlkeneConfiguration.supportedBy from TetraStereo.Engine.RingAlkeneConfiguration
open private tree_root unpack from TetraStereo.Engine.RingRawForkExchange
open private all_sources unit_order emitted_iff from TetraStereo.Engine.RingValenceLeaves
open private raw_order_le_one from TetraStereo.Engine.RingValenceRankTotal
open private single_child from TetraStereo.Engine.RingSaturatedComponentTotal
open private RawMolecule.canonicalChildren_atom_count from TetraStereo.OneCenter.ProductionCIPMultiplicity

private theorem child_tree {m gen p t u} (tree : RingCoreCopies.occurrenceTree? m gen p = some t)
    (member : u ∈ RingAlkeneAuxiliary.children t) :
    ∃ k, RingAlkeneAuxiliary.source u ∈ m.canonicalChildren p ∧
      RingCoreCopies.occurrenceTree? m k (RingAlkeneAuxiliary.source u) = some u := by
  cases gen with
  | zero =>
    unfold RingCoreCopies.occurrenceTree? at tree
    split at tree <;> try contradiction
    simp [← Option.some.inj tree,RingAlkeneAuxiliary.children,CanonicalSourceForest.toList] at member
  | succ k =>
    obtain ⟨cs,built,eq⟩ := Option.bind_eq_some_iff.mp tree
    rw [← Option.some.inj eq] at member
    simp only [RingAlkeneAuxiliary.children,unpack] at member
    obtain ⟨q,hq,sub⟩ := RingRetainedUnitPass.forOutput built member
    exact ⟨k,tree_root sub ▸ hq,tree_root sub ▸ sub⟩

private def Incoming (m : RawMolecule) (p : CanonicalBranchNode) (c : Cursor) : Prop :=
  match c.back with
  | none => p.parent = p.atom
  | some t => (RingAlkeneAuxiliary.source t).provenance = .realAtom ∧
      (RingAlkeneAuxiliary.source t).atom = p.parent ∧ m.bondOrder p.atom p.parent = 1

private structure Location (m : RawMolecule) (root : Nat) (c : Cursor) (p : CanonicalBranchNode) : Prop where
  generated : ∃ k, RingCoreCopies.occurrenceTree? m k p = some c.tree
  valid : p.atom < m.atomCount
  head : p.history.head? = some p.atom
  trace : ∃ path, p.history.reverse = root :: path
  incoming : Incoming m p c
  parent_seen : p.parent ∈ p.history
  distinct : p.provenance = .realAtom → p.history.Nodup
  edges : p.history.IsChain (fun a b => 0 < m.bondOrder b a)

private abbrev Located (m : RawMolecule) (root : Nat) (c : Cursor) :=
  Location m root c (RingAlkeneAuxiliary.source c.tree)

private theorem step_located {m : RawMolecule} (admit : m.Admissible)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {root c u} (loc : Located m root c)
    (member : u ∈ RingAlkeneAuxiliary.children c.tree) : Located m root (c.enter u) := by
  obtain ⟨⟨_,tree⟩,_,head,⟨path,trace⟩,_,_,distinct,chain⟩ := loc
  obtain ⟨_,child,sub⟩ := child_tree tree member
  let p := RingAlkeneAuxiliary.source c.tree
  let q := RingAlkeneAuxiliary.source u
  have live : p.provenance = .realAtom := by
    change q ∈ m.canonicalChildren p at child
    cases h : p.provenance <;> simp_all [canonicalChildren,CanonicalBranchNode.forcedLeaf]
  have edge := ((emitted_iff admit single live head q.atom).mp ⟨q,child,rfl⟩).1
  have data := LocalizedGenericMarkedRecalculation.mem_canonicalChildren m p q child
  have range := data.2.2 (fun b hb => ⟨(admit.1 b hb).1,(admit.1 b hb).2.1⟩)
  have hist := m.canonicalChildren_history p q child
  refine ⟨⟨_,sub⟩,range,?_,⟨path ++ [q.atom],?_⟩,?_,?_,?_,?_⟩
  · change q.history.head? = some q.atom
    simp [hist]
  · change q.history.reverse = root :: _
    rw [hist,List.reverse_cons,trace]
    rfl
  · change p.provenance = .realAtom ∧ p.atom = q.parent ∧ m.bondOrder q.atom q.parent = 1
    rw [m.canonicalChildren_parent_eq p q child,m.bondOrder_symm]
    exact ⟨live,rfl,Nat.le_antisymm (raw_order_le_one single _ _) edge⟩
  · change q.parent ∈ q.history
    rw [hist,m.canonicalChildren_parent_eq p q child]
    exact List.mem_cons_of_mem _ (List.mem_of_mem_head? head)
  · intro real
    change q.provenance = .realAtom at real
    change q.history.Nodup
    rw [hist,List.nodup_cons]
    exact ⟨data.2.1 (by simp [CanonicalBranchNode.forcedLeaf,real]),distinct live⟩
  · change q.history.IsChain _
    obtain ⟨rest,prior⟩ := List.head?_eq_some_iff.mp head
    change p.history = p.atom :: rest at prior
    rw [hist,prior,List.isChain_cons_cons]
    exact ⟨edge,prior ▸ chain⟩

private theorem located {m : RawMolecule} (admit : m.Admissible)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {gen root view c}
    (tree : RingCoreCopies.occurrenceTree? m gen (canonicalCenterRoot root) = some view)
    (valid : root < m.atomCount) (route : Reach ⟨view,none⟩ c) : Located m root c := by
  have initial : Located m root ⟨view,none⟩ := by
    unfold Located
    simp only [tree_root tree]
    exact ⟨⟨_,tree⟩,valid,rfl,⟨[],rfl⟩,rfl,by simp [canonicalCenterRoot],by simp [canonicalCenterRoot],.singleton _⟩
  suffices move : ∀ {a b : Cursor}, Reach a b → Located m root a → Located m root b from move route initial
  intro a b reach start
  induction reach with
  | here => exact start
  | step mem _ ih => exact ih (step_located admit single start mem)

private theorem first_index (a : Nat) (xs : List Nat) : xs.idxOf? a = firstNatIndex? a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases eq : x = a <;> simp [List.idxOf?_cons,firstNatIndex?,eq,ih]

private theorem heads {m : RawMolecule} (admit : m.Admissible) (single : ∀ b ∈ m.bonds, b.kind = .single)
    {root c} (loc : Located m root c) (live : (RingAlkeneAuxiliary.source c.tree).provenance = .realAtom) :
    c.sides.all (RingAlkeneAuxiliary.donorHead m root (RingAlkeneAuxiliary.source c.tree).history.reverse.tail) = true := by
  obtain ⟨⟨_,tree⟩,_,head,⟨path,trace⟩,back,_⟩ := loc
  let p := RingAlkeneAuxiliary.source c.tree
  rw [trace,List.tail_cons]
  have site : path.getLast?.getD root = p.atom := by
    apply Option.some.inj
    rw [← List.getLast?_cons,← trace,List.getLast?_reverse]
    exact head
  apply List.all_eq_true.mpr
  intro u hu
  rcases List.mem_append.mp hu with prev | out
  · cases h : c.back with
    | none => simp [h] at prev
    | some t =>
      have eq : u = t := by simpa [h] using prev
      unfold Incoming at back
      rw [h] at back
      simp [RingAlkeneAuxiliary.donorHead,eq,back.1]
  · obtain ⟨_,child,sub⟩ := child_tree tree out
    let q := RingAlkeneAuxiliary.source u
    rcases single_child single child with real | ⟨d,tag⟩
    · simp [RingAlkeneAuxiliary.donorHead,real]
    · apply (RingAlkeneAuxiliary.donorHead_ring_iff tag).mpr
      obtain ⟨seen,stored,_⟩ := m.canonicalChildren_ringDuplicate_data p q head child d tag
      obtain ⟨i,found,idx⟩ := canonicalHistoryDistance_eq_index_of_mem p q.atom seen
      have edge := ((emitted_iff admit single live head q.atom).mp ⟨q,child,rfl⟩).1
      have empty : RingAlkeneAuxiliary.children u = [] := by
        have leaves := all_sources sub
        simpa [canonicalChildren,CanonicalBranchNode.forcedLeaf,tag] using leaves
      rw [site]
      refine ⟨by simp [empty],m.canonicalChildren_parent_eq p q child,
        Nat.le_antisymm (raw_order_le_one single _ _) edge,?_,?_⟩
      · rw [← trace,List.reverse_reverse]
        exact m.canonicalChildren_history p q child
      · rw [← trace,first_index,stored,idx]
        exact found

private theorem incidence_perm {m : RawMolecule} (admit : m.StereochemicalAdmissible)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {root c} (loc : Located m root c)
    (live : (RingAlkeneAuxiliary.source c.tree).provenance = .realAtom) :
    (c.sides.map fun u => (RingAlkeneAuxiliary.source u).atom).Perm (m.writtenNeighbors (RingAlkeneAuxiliary.source c.tree).atom) := by
  let p := RingAlkeneAuxiliary.source c.tree
  obtain ⟨⟨_,tree⟩,valid,head,_,back,_⟩ := loc
  obtain ⟨nodup,bounded,mem⟩ := WrittenNeighborExact.at m admit.2 ⟨p.atom,valid⟩
  apply List.perm_iff_count.mpr
  intro a
  have count := RawMolecule.canonicalChildren_atom_count m p a live admit.1.1 admit.1.2 head
  have sources := all_sources tree
  have out : ((RingAlkeneAuxiliary.children c.tree).map (fun u => (RingAlkeneAuxiliary.source u).atom)).count a =
      m.canonicalBondOrder p a - (if a = p.parent then 1 else 0) := by
    rw [← count,← sources,List.count_eq_countP,List.countP_map,List.countP_map]
    rfl
  have pos : 0 < m.canonicalBondOrder p a ↔ 0 < m.bondOrder p.atom a :=
    ⟨m.canonicalBondOrder_pos_imp_bondOrder_pos p a head,
      AuthoritativeCIPValenceBondingNumber.canonicalBondOrder_pos_of_bondOrder_pos m p a⟩
  have bound := unit_order single p a
  have physical : (m.writtenNeighbors p.atom).count a = m.canonicalBondOrder p a := by
    by_cases incl : a ∈ m.writtenNeighbors p.atom
    · rw [List.count_eq_one_of_mem nodup incl]
      exact (Nat.le_antisymm bound (pos.mpr ((mem ⟨a,bounded _ incl⟩).mp incl))).symm
    · rw [List.count_eq_zero_of_not_mem incl]
      symm
      apply Nat.eq_zero_of_not_pos
      intro positive
      have edge := pos.mp positive
      have near := m.neighbor_lt_atomCount_of_bondOrder_pos admit.1.1 p.atom a
        (by rintro rfl; simp [bondOrder] at edge) edge
      exact incl ((mem ⟨a,near⟩).mpr edge)
  change (List.map _ (c.back.toList ++ RingAlkeneAuxiliary.children c.tree)).count a = (m.writtenNeighbors p.atom).count a
  rw [List.map_append,List.count_append,out,physical]
  unfold Incoming at back
  cases h : c.back with
  | none =>
    rw [h] at back
    change p.parent = p.atom at back
    by_cases eq : a = p.parent
    · have self : m.bondOrder p.atom a = 0 := by rw [eq,back]; simp [bondOrder]
      have zero := Nat.eq_zero_of_not_pos (fun x => (Nat.ne_of_gt (pos.mp x)) self)
      rw [zero]
      simp
    · simp [eq]
  | some t =>
    rw [h] at back
    obtain ⟨_,atom,edge⟩ := back
    change (RingAlkeneAuxiliary.source t).atom = p.parent at atom
    by_cases eq : a = p.parent
    · have positive : 0 < m.canonicalBondOrder p a := pos.mpr (by rw [eq]; exact edge.symm ▸ Nat.zero_lt_one)
      simp [eq,atom] at *
      omega
    · simp [atom,eq,Ne.symm eq]

/-- Every reachable real four-coordinate carbon in the production occurrence tree yields a
raw constitutional table in both closure frames, including interior sites. -/
theorem carbon_occurrence_ranks {m : RawMolecule} (admit : m.StereochemicalAdmissible)
    {many} (separated : RingValenceLeaves.Separated m many)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {root} (valid : root < m.atomCount) :
    ∃ view, RingAlkeneAuxiliary.coreTree? m root [] = some view ∧
      ∀ c : Cursor, Reach ⟨view,none⟩ c →
      let n := RingAlkeneAuxiliary.source c.tree
      n.provenance = .realAtom → m.atomZAt n.atom = 6 → (m.writtenNeighbors n.atom).length = 4 →
      ∀ metric, ∃ rs, rawRanks? m root n.history.reverse.tail metric = some rs := by
  obtain ⟨view,actual,total⟩ := RingValenceRankTotal.raw_ranks_total admit single separated valid
  refine ⟨view,actual,?_⟩
  intro c route n live carbon four metric
  unfold RingAlkeneAuxiliary.coreTree? at actual
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨_,_,tree⟩ := Option.bind_eq_some_iff.mp rest
  have loc := located admit.1 single tree valid route
  obtain ⟨nd,bound,membership⟩ := WrittenNeighborExact.at m admit.2 ⟨n.atom,loc.valid⟩
  have neighbors : RingSilentPair.Neighbors m n.atom (m.writtenNeighbors n.atom) := by
    refine ⟨nd,bound,?_⟩
    intro b
    split_ifs with h
    · exact Nat.le_antisymm (raw_order_le_one single _ _) ((membership b).mp h)
    · exact Nat.eq_zero_of_not_pos (mt (membership b).mpr h)
  apply total c route live _ _ metric
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact ⟨⟨carbon,four⟩,neighbors⟩
  · simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨heads admit.1 single loc live,incidence_perm admit single loc live⟩

open private reach_child from TetraStereo.Engine.RingSaturatedComponentTotal
open private followed walk_data from TetraStereo.Engine.RingRawForkExchange

private theorem follow_reach (steps : List Nat) {c dst : Cursor}
    (read : RingTwoSidedDonors.follow? steps c = some dst) : Reach c dst := by
  induction steps generalizing c with
  | nil => cases read; exact .here
  | cons a steps ih =>
    unfold RingTwoSidedDonors.follow? at read
    split at read <;> try contradiction
    rename_i u selected
    have hit : u ∈ (RingAlkeneAuxiliary.children c.tree).filter
        (fun t => !(RingAlkeneAuxiliary.source t).forcedLeaf && (RingAlkeneAuxiliary.source t).atom == a) := by
      rw [selected]; simp
    exact .step (List.mem_filter.mp hit).1 (ih read)

/-- Extend a real occurrence by a written walk with no repeated atom.
Every requested edge selects a real child of that very occurrence. -/
private theorem realize {m : RawMolecule} (admit : m.Admissible)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {root : Nat} {start : Cursor} (steps : List Nat)
    {c : Cursor} (route : Reach start c) (loc : Located m root c)
    (live : (RingAlkeneAuxiliary.source c.tree).provenance = .realAtom)
    (simple : ((RingAlkeneAuxiliary.source c.tree).history.reverse ++ steps).Nodup)
    (edges : ((RingAlkeneAuxiliary.source c.tree).atom :: steps).IsChain (fun a b => 0 < m.bondOrder a b)) :
    ∃ dst : Cursor, Reach start dst ∧ (RingAlkeneAuxiliary.source dst.tree).provenance = .realAtom ∧
      (RingAlkeneAuxiliary.source dst.tree).history.reverse =
        (RingAlkeneAuxiliary.source c.tree).history.reverse ++ steps := by
  induction steps generalizing c with
  | nil => exact ⟨c,route,live,by simp⟩
  | cons a steps ih =>
    let p := RingAlkeneAuxiliary.source c.tree
    obtain ⟨_,tree⟩ := loc.generated
    have head := loc.head
    have parent := loc.parent_seen
    obtain ⟨edge,tail⟩ := List.isChain_cons_cons.mp edges
    have fresh : a ∉ p.history := fun seen =>
      simple.disjoint (List.mem_reverse.mpr seen) (List.mem_cons_self ..)
    obtain ⟨q,hq,qa⟩ := (emitted_iff admit single live head a).mpr ⟨edge,fun eq => fresh (eq ▸ parent)⟩
    have src := all_sources tree
    rw [← src] at hq
    obtain ⟨u,member,rfl⟩ := List.mem_map.mp hq
    have child := src ▸ List.mem_map_of_mem member
    have real : (RingAlkeneAuxiliary.source u).provenance = .realAtom := by
      rcases single_child single child with r | ⟨d,tag⟩
      · exact r
      · have seen := (m.canonicalChildren_ringDuplicate_data p _ head child d tag).1
        exact False.elim (fresh (qa ▸ seen))
    have hist := m.canonicalChildren_history p _ child
    have next : (RingAlkeneAuxiliary.source u).history.reverse = p.history.reverse ++ [a] := by
      rw [hist,List.reverse_cons,qa]
    have extend := ih (reach_child route member) (step_located admit single loc member) real
    obtain ⟨dst,found,realDst,history⟩ := extend
      (by simpa only [Cursor.enter,next,List.append_assoc,List.singleton_append] using simple)
      (by simpa only [Cursor.enter,qa] using tail)
    exact ⟨dst,found,realDst,by simpa only [Cursor.enter,next,List.append_assoc,List.singleton_append] using history⟩

/-- A raw query on an admitted, degree-separated all-single molecule succeeds exactly on the
simple physical paths ending at four-coordinate carbon. The conditions use only the input
graph and queried atom list. Both duplicate-distance metrics have this domain. -/
theorem separated_rank_domain {m : RawMolecule} (admit : m.StereochemicalAdmissible)
    {many} (separated : RingValenceLeaves.Separated m many) (single : ∀ b ∈ m.bonds, b.kind = .single)
    {root : Nat} (valid : root < m.atomCount) (path : List Nat) (metric : Metric) :
    (∃ rs, rawRanks? m root path metric = some rs) ↔
    (root :: path).Nodup ∧ (root :: path).IsChain (fun a b => 0 < m.bondOrder a b) ∧
      m.atomZAt (path.getLast?.getD root) = 6 ∧ (m.writtenNeighbors (path.getLast?.getD root)).length = 4 := by
  obtain ⟨view,actual,total⟩ := carbon_occurrence_ranks admit separated single valid
  have h := actual
  unfold RingAlkeneAuxiliary.coreTree? at h
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,tree⟩ := Option.bind_eq_some_iff.mp rest
  have terminal {n : CanonicalBranchNode} (trace : n.history.reverse = root :: path)
      (head : n.history.head? = some n.atom) : path.getLast?.getD root = n.atom := by
    apply Option.some.inj
    rw [← List.getLast?_cons,← trace,List.getLast?_reverse,head]
  constructor
  · rintro ⟨rs,ranked⟩
    obtain ⟨_,built,next⟩ := Option.bind_eq_some_iff.mp ranked
    rw [actual] at built
    cases built
    obtain ⟨c,found,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨ks,keys,_⟩ := Option.bind_eq_some_iff.mp next
    have route := follow_reach path found
    have loc := located admit.1 single tree valid route
    have atSite := tree_root (followed path _ _ _ _ tree found).2
    obtain ⟨trace,_,live⟩ := walk_data (canonicalCenterRoot root) path rfl rfl
    rw [← atSite] at trace live
    change (RingAlkeneAuxiliary.source c.tree).history.reverse = root :: path at trace
    have unique := List.nodup_reverse.mpr (loc.distinct live)
    have chain := List.isChain_reverse.mpr loc.edges
    rw [trace] at unique chain
    unfold keysAt? at keys
    obtain ⟨_,guarded,_⟩ := Option.bind_eq_some_iff.mp keys
    simp [guard] at guarded
    rw [terminal trace loc.head]
    exact ⟨unique,chain,guarded.1,guarded.2.1⟩
  · rintro ⟨unique,chain,carbon,four⟩
    have init := located admit.1 single tree valid (.here : Reach ⟨view,none⟩ ⟨view,none⟩)
    have src := tree_root tree
    obtain ⟨dst,route,live,trace⟩ := realize admit.1 single path .here init
      (by rw [src]; rfl) (by simpa only [src,canonicalCenterRoot,List.reverse_singleton,List.singleton_append] using unique)
      (by simpa only [src,canonicalCenterRoot] using chain)
    rw [src] at trace
    change (RingAlkeneAuxiliary.source dst.tree).history.reverse = root :: path at trace
    have loc := located admit.1 single tree valid route
    obtain ⟨rs,ranked⟩ := total dst route live (terminal trace loc.head ▸ carbon) (terminal trace loc.head ▸ four) metric
    exact ⟨rs,by simpa only [trace,List.tail_cons] using ranked⟩

/-- On the fully written saturated intake, four neighbors follow from the
element at the endpoint. Paths may begin at any atom, including hydrogen. -/
theorem raw_ranks_iff_simple_carbon_path {m : RawMolecule}
    (ok : RingAlkeneConfiguration.supported m = true) (single : ∀ b ∈ m.bonds, b.kind = .single)
    {root : Nat} (valid : root < m.atomCount) (path : List Nat) (metric : Metric) :
    (∃ rs, rawRanks? m root path metric = some rs) ↔
    (root :: path).Nodup ∧ (root :: path).IsChain (fun a b => 0 < m.bondOrder a b) ∧
      m.atomZAt (path.getLast?.getD root) = 6 := by
  have checked := ok
  unfold RingAlkeneConfiguration.supported RingAlkeneConfiguration.supportedBy at checked
  simp only [Bool.and_eq_true] at checked
  have admit := m.stereochemicalAdmissible?_eq_true_iff.mp checked.1.1
  rw [separated_rank_domain admit (RingValenceRankTotal.supported_separated ok single) single valid]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · exact And.left
  · intro carbon
    let a := path.getLast?.getD root
    have range : a < m.atomCount := by
      by_contra! outside
      have miss : m.atomAt? a = none := by
        rw [atomAt?,RingHydrogenCompletion.listGet?_eq_getElem?]
        exact List.getElem?_eq_none outside
      change m.atomZAt a = 6 at carbon
      simp [atomZAt,miss] at carbon
    exact ⟨carbon,(RingValenceRankTotal.carbon_neighbors ok single ⟨a,range⟩ carbon).1⟩

private theorem map_read {α β γ : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (read : xs.mapM f = some ys) (input : α → γ) (output : β → γ)
    (row : ∀ x y, f x = some y → output y = input x) : ys.map output = xs.map input := by
  have rel := CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ read
  clear read
  induction rel with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,row _ _ h,ih]

/-- Every successful raw table identifies the four distinct physical
neighbors of its endpoint, including the incoming neighbor at an interior carbon. -/
theorem ranked_neighbors {m : RawMolecule} {root path metric rs}
    (ranked : rawRanks? m root path metric = some rs) :
    rs.length = 4 ∧ (rs.map RingAlkeneDonors.Ray.atom).Perm (m.writtenNeighbors (path.getLast?.getD root)) := by
  obtain ⟨view,built,next⟩ := Option.bind_eq_some_iff.mp ranked
  obtain ⟨c,found,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨ks,keys,ranks⟩ := Option.bind_eq_some_iff.mp next
  unfold RingAlkeneAuxiliary.coreTree? at built
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_,_,tree⟩ := Option.bind_eq_some_iff.mp rest
  have atSite := tree_root (followed path _ _ _ _ tree found).2
  obtain ⟨trace,head,_⟩ := walk_data (canonicalCenterRoot root) path rfl rfl
  rw [← atSite] at trace head
  change (RingAlkeneAuxiliary.source c.tree).history.reverse = root :: path at trace
  have last : path.getLast?.getD root = (RingAlkeneAuxiliary.source c.tree).atom := by
    apply Option.some.inj
    rw [← List.getLast?_cons,← trace,List.getLast?_reverse,head]
  unfold keysAt? at keys
  obtain ⟨_,physical,rest⟩ := Option.bind_eq_some_iff.mp keys
  obtain ⟨_,sides,read⟩ := Option.bind_eq_some_iff.mp rest
  simp [guard] at physical sides
  have keysEq := map_read read (fun s => (RingAlkeneAuxiliary.source s).atom) Prod.fst (by
    intro x y h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    rfl)
  have raysEq := map_read ranks (fun (p : LigandKey × Nat) => p.1.1) RingAlkeneDonors.Ray.atom (by
    rintro ⟨⟨a,k⟩,i⟩ y h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    rfl)
  change rs.map RingAlkeneDonors.Ray.atom = ks.zipIdx.map (Prod.fst ∘ Prod.fst) at raysEq
  rw [← List.map_map,List.zipIdx_map_fst,keysEq] at raysEq
  rw [last]
  have perm := raysEq ▸ sides.2
  exact ⟨by simpa only [List.length_map,physical.2.1] using perm.length_eq,perm⟩

end TetraStereo.Engine.RingInteriorCarbonRanks

assert_kernel_only TetraStereo.Engine.RingInteriorCarbonRanks.carbon_occurrence_ranks
assert_kernel_only TetraStereo.Engine.RingInteriorCarbonRanks.raw_ranks_iff_simple_carbon_path
assert_kernel_only TetraStereo.Engine.RingInteriorCarbonRanks.separated_rank_domain
assert_kernel_only TetraStereo.Engine.RingInteriorCarbonRanks.ranked_neighbors
