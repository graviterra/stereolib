import RingReturnStem
import PartnerDonorBranches
import TetraStereo.Engine.RingInteriorCarbonRanks

namespace RingReturnWalk
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCoreCopies
open CyclicOximeOccurrenceStem
open private RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children from TetraStereo.Engine.RingAlkeneAuxiliary
open private child from TetraStereo.Engine.RingEndocyclicCoreCut
open private singles singles_iff single_copies from PartnerDonorBranches
open private canonical_single from PartnerHydrogenLeaves
open private all_sources from TetraStereo.Engine.RingValenceLeaves
open private child_tree from TetraStereo.Engine.RingInteriorCarbonRanks
open private tree_root from TetraStereo.Engine.RingRawForkExchange

abbrev nextNode (p : CanonicalBranchNode) (a : Nat) := child p (a,0)

/-- A complete inventory of single bonds determines the next occurrences,
including a closure when an outgoing atom already lies in this path's history. -/
theorem single_children {m : RawMolecule} {p : CanonicalBranchNode} {xs : List Nat}
    (live : p.forcedLeaf = false) (noSelf : p.atom ∉ p.parent :: xs)
    (physical : (PartnerDonorBranches.inventory m p.atom).Perm (singles (p.parent :: xs))) :
    (m.canonicalChildren p).Perm (xs.map (nextNode p)) := by
  have orders (a : Nat) (ha : a ∈ p.parent :: xs) : m.canonicalBondOrder p a = 1 := by
    apply canonical_single
    apply PartnerDonorBranches.local_order m p.atom a 1 (fun eq => noSelf (eq.symm ▸ ha))
    · exact physical.mem_iff.mpr ((singles_iff ..).mpr ⟨ha,rfl⟩)
    · intro w hw
      exact ((singles_iff ..).mp (physical.mem_iff.mp hw)).2
  have out := PartnerDonorBranches.children_from_inventory m p _ live physical
  simpa [single_copies _ _ _ orders,List.map_map,nextNode,Function.comp_def] using out

private def Ordinary (p : CanonicalBranchNode) :=
  p.provenance = .realAtom ∨ ∃ d, p.provenance = .ringDuplicate d

private theorem single_origin (p : CanonicalBranchNode) (a : Nat) : Ordinary (nextNode p a) := by
  by_cases seen : a ∈ p.history <;> simp [Ordinary,nextNode,child,seen]

private theorem tag {m : RawMolecule} {t p z} (src : RingAlkeneAuxiliary.source t = p)
    (kind : Ordinary p) (num : m.atomZAt p.atom = z) : labeled m t z := by
  rcases kind with h|⟨_,h⟩ <;> simp [labeled,src,canonicalRule1aLabelAuthoritative?,h,num]

/-- A walk specified using the raw bond table and the entering history.
At each interior carbon, the three other neighbours are the continuing
carbon and two singly bonded terminal hydrogens. The last carbon may be
a revisit. Physical bond records can appear in any order and orientation. -/
inductive Walk (m : RawMolecule) : CanonicalBranchNode → List Nat → CanonicalBranchNode → Prop
  | stop {p} (kind : p.provenance = .realAtom ∨ ∃ d, p.provenance = .ringDuplicate d)
      (carbon : m.atomZAt p.atom = 6) : Walk m p [] p
  | step {p n last next h j} (live : p.provenance = .realAtom) (carbon : m.atomZAt p.atom = 6)
      (noSelf : p.atom ∉ [p.parent,next,h,j])
      (localBonds : (PartnerDonorBranches.inventory m p.atom).Perm (singles [p.parent,next,h,j]))
      (one : m.atomZAt h = 1) (two : m.atomZAt j = 1)
      (hBonds : PartnerDonorBranches.inventory m h = [(p.atom,1)])
      (jBonds : PartnerDonorBranches.inventory m j = [(p.atom,1)])
      (tail : Walk m (nextNode p next) n last) : Walk m p (next :: n) last

private theorem reorder {α β : Type} (f : α → β) {xs : List α} {ys : List β}
    (perm : (xs.map f).Perm ys) : ∃ zs, xs.Perm zs ∧ zs.map f = ys := by
  induction ys generalizing xs with
  | nil =>
    have empty : xs = [] := by simpa using List.Perm.nil_eq perm.symm
    subst xs; exact ⟨[],.nil,rfl⟩
  | cons y ys ih =>
    classical
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr List.mem_cons_self)
    have split := List.perm_cons_erase hv
    have tail : ((xs.erase v).map f).Perm ys := ((split.map f).symm.trans perm).cons_inv
    obtain ⟨zs,moved,eqn⟩ := ih tail
    exact ⟨v::zs,split.trans (moved.cons v),by simp [eqn]⟩

private theorem hydrogen_leaf {m : RawMolecule} {p : CanonicalBranchNode} {h gen t}
    (built : occurrenceTree? m gen (RingAlkeneAuxiliary.source t) = some t)
    (src : RingAlkeneAuxiliary.source t = nextNode p h) (z : m.atomZAt h = 1)
    (away : h ≠ p.atom) (bonds : PartnerDonorBranches.inventory m h = [(p.atom,1)]) : HLeaf m t := by
  refine ⟨tag src (single_origin ..) z,?_⟩
  have eqn := all_sources built
  rw [src] at eqn
  have empty : m.canonicalChildren (nextNode p h) = [] := by
    cases flag : (nextNode p h).forcedLeaf with
    | true => simp [canonicalChildren,flag]
    | false =>
      have out := single_children (xs := []) (m := m) flag (by simpa [nextNode,child] using away)
        (show (PartnerDonorBranches.inventory m h).Perm [(p.atom,1)] from bonds ▸ .refl _)
      exact (List.Perm.nil_eq out.symm).symm
  exact List.map_eq_nil_iff.mp (eqn.trans empty)

private theorem at_step {m : RawMolecule} {p : CanonicalBranchNode} {next h j gen t}
    (built : occurrenceTree? m gen p = some t) (live : p.provenance = .realAtom)
    (noSelf : p.atom ∉ [p.parent,next,h,j])
    (bonds : (PartnerDonorBranches.inventory m p.atom).Perm (singles [p.parent,next,h,j]))
    (one : m.atomZAt h = 1) (two : m.atomZAt j = 1)
    (hBonds : PartnerDonorBranches.inventory m h = [(p.atom,1)])
    (jBonds : PartnerDonorBranches.inventory m j = [(p.atom,1)]) :
    ∃ c H J cg, (RingAlkeneAuxiliary.children t).Perm [c,H,J] ∧
      RingAlkeneAuxiliary.source c = nextNode p next ∧ occurrenceTree? m cg (nextNode p next) = some c ∧
      (RingAlkeneAuxiliary.source H).atom = h ∧ (RingAlkeneAuxiliary.source J).atom = j ∧
      HLeaf m H ∧ HLeaf m J := by
  have can := single_children (xs := [next,h,j]) (by simp [CanonicalBranchNode.forcedLeaf,live]) noSelf bonds
  obtain ⟨kids,order,eqn⟩ := reorder RingAlkeneAuxiliary.source (xs := RingAlkeneAuxiliary.children t)
    (ys := [nextNode p next,nextNode p h,nextNode p j]) (by rw [all_sources built]; exact can)
  simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at eqn
  obtain ⟨c,_,rfl,sc,H,_,rfl,sh,J,_,rfl,sj,rfl⟩ := eqn
  have desc (u) (hu : u ∈ [c,H,J]) := child_tree built (order.mem_iff.mpr hu)
  obtain ⟨cg,_,cb⟩ := desc c (by simp)
  obtain ⟨hg,_,hb⟩ := desc H (by simp)
  obtain ⟨jg,_,jb⟩ := desc J (by simp)
  refine ⟨c,H,J,cg,order,sc,sc ▸ cb,congrArg CanonicalBranchNode.atom sh,congrArg CanonicalBranchNode.atom sj,
    hydrogen_leaf hb sh one ?_ hBonds,hydrogen_leaf jb sj two ?_ jBonds⟩
  all_goals intro e; apply noSelf; simp [e]

/-- Any complete generated tree over this raw walk contains the required
occurrence stem and reaches its specified atom, parent, history and origin. -/
theorem lift {m p n last} (w : Walk m p n last) {gen t}
    (built : occurrenceTree? m gen p = some t) :
    ∃ tip, Path m n.length t tip ∧ RingAlkeneAuxiliary.source tip = last := by
  induction w generalizing gen t with
  | stop kind carbon => exact ⟨t,.stop (tag (tree_root built) kind carbon),tree_root built⟩
  | @step p n last next h j live z noSelf bonds one two hBonds jBonds tail ih =>
    obtain ⟨c,H,J,_,order,_,cb,_,_,hl,jl⟩ := at_step built live noSelf bonds one two hBonds jBonds
    obtain ⟨tip,sp,endId⟩ := ih cb
    exact ⟨tip,.step (tag (tree_root built) (Or.inl live) z) order hl jl sp,endId⟩

open private RingAlkeneAuxiliary.cut RingAlkeneAuxiliary.incidentAt? from TetraStereo.Engine.RingAlkeneAuxiliary

private theorem reverse_step {m t c h j back k tip} (z : labeled m t 6)
    (children : (RingAlkeneAuxiliary.children t).Perm [c,h,j]) (one : HLeaf m h) (two : HLeaf m j)
    (sp : Path m k back tip) : Path m (k+1) (RingAlkeneAuxiliary.cut t c (some back)) tip := by
  apply Path.step (t := RingAlkeneAuxiliary.cut t c (some back)) (c := back) (h := h) (j := j) (by exact z) _ one two sp
  simpa [RingAlkeneAuxiliary.cut,RingAlkeneAuxiliary.children] using (children.erase c).cons back

/-- Following the raw itinerary also constructs the reverse component used
by the production incidence reader. At each internal cut the incoming
branch becomes the carbon continuation; both hydrogen siblings survive. -/
theorem reverse {m p itinerary last} (walk : Walk m p itinerary last) (realEnd : last.provenance = .realAtom)
    {gen t back k initial} (built : occurrenceTree? m gen p = some t) (incoming : Path m k back initial) :
    ∃ tip returned, RingAlkeneAuxiliary.source tip = last ∧
      RingAlkeneAuxiliary.incidentAt? itinerary (some back) t = some (returned :: RingAlkeneAuxiliary.children tip) ∧
      Path m (k+itinerary.length) returned initial := by
  induction walk generalizing gen t back k with
  | stop kind z => exact ⟨t,back,tree_root built,rfl,incoming⟩
  | @step p rest last next h j live z noSelf bonds one two hBonds jBonds tail ih =>
    obtain ⟨c,H,J,cg,order,sc,cb,hs,js,hl,jl⟩ := at_step built live noSelf bonds one two hBonds jBonds
    have nextFacts : (nextNode p next).provenance = .realAtom ∧ m.atomZAt next = 6 := by
      cases tail <;> exact ⟨by assumption,by assumption⟩
    have hn : h ≠ next := by intro eqn; rw [eqn,nextFacts.2] at one; contradiction
    have jn : j ≠ next := by intro eqn; rw [eqn,nextFacts.2] at two; contradiction
    have onlyCarbon : ((RingAlkeneAuxiliary.children t).filter (fun v =>
        !(RingAlkeneAuxiliary.source v).forcedLeaf && (RingAlkeneAuxiliary.source v).atom == next)) = [c] := by
      let take := fun v => !(RingAlkeneAuxiliary.source v).forcedLeaf && (RingAlkeneAuxiliary.source v).atom == next
      have yes : take c = true := by simp [take,sc,CanonicalBranchNode.forcedLeaf,nextFacts.1]; rfl
      have noH : take H = false := by simp [take,hs,hn]
      have noJ : take J = false := by simp [take,js,jn]
      have unique := order.filter take
      rw [show [c,H,J].filter take = [c] by simp [yes,noH,noJ]] at unique
      exact List.perm_singleton.mp unique
    have previous := reverse_step (tag (tree_root built) (Or.inl live) z) order hl jl incoming
    obtain ⟨tip,r,endId,found,sp⟩ := ih realEnd cb previous
    refine ⟨tip,r,endId,?_,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using sp⟩
    simpa only [RingAlkeneAuxiliary.incidentAt?,onlyCarbon] using found


end RingReturnWalk
assert_kernel_only RingReturnWalk.single_children
assert_kernel_only RingReturnWalk.lift

namespace RingReturnWalk
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine CyclicOximeOccurrenceStem
open TetraStereo.UniversalProof.NativeRingRuntimeChildren (perm_three_cases)
open private RingAlkeneAuxiliary.children RingAlkeneAuxiliary.source from TetraStereo.Engine.RingAlkeneAuxiliary

private theorem start_carbon {m n t u} (sp : Path m n t u) : labeled m t 6 := by
  cases sp <;> assumption

/-- The executable stem reader finds every witnessed path, including
either ordering of the hydrogen children and repeated hydrogen keys. -/
theorem peel_complete {m n t tip} (sp : Path m n t tip) :
    peel? m n t = some ⟨tip,sp⟩ := by
  induction sp with
  | stop carbon => simp [peel?,carbon]
  | @step n t c h j tip z perm hl jl child ih =>
    have six := start_carbon child
    have different {a : Tree} (one : labeled m a 1) : ¬ labeled m a 6 := by
      intro six
      unfold labeled at six one
      rw [six] at one
      contradiction
    have hH := different hl.1
    have jH := different jl.1
    have hn : h ≠ c := fun e => hH (e ▸ six)
    have jn : j ≠ c := fun e => jH (e ▸ six)
    have swapped := perm.trans ((List.Perm.swap _ _ []).cons c)
    rcases perm_three_cases _ _ _ _ perm with eqn|eqn|eqn|eqn|eqn|eqn <;>
      simp [peel?,z,eqn,six,hH,jH,hn,jn,ih] <;>
      first | exact ⟨hl,jl⟩ | exact ⟨jl,hl⟩ | exact ⟨eqn ▸ perm,hl,jl⟩ | exact ⟨eqn ▸ swapped,jl,hl⟩

theorem raw_peel {m p itinerary last} (walk : Walk m p itinerary last) {gen t}
    (built : RingCoreCopies.occurrenceTree? m gen p = some t) :
    ∃ w, peel? m itinerary.length t = some w ∧ RingAlkeneAuxiliary.source w.val = last := by
  obtain ⟨tip,sp,src⟩ := lift walk built
  exact ⟨⟨tip,sp⟩,peel_complete sp,src⟩

end RingReturnWalk
assert_kernel_only RingReturnWalk.raw_peel
assert_kernel_only RingReturnWalk.reverse
