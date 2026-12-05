import TetraStereo.Engine.RingValenceLeaves
import TetraStereo.Engine.RingHydrogenValenceCounts
import TetraStereo.OneCenter.ExplicitHydrogenDoubleBondEndpointCount
import TetraStereo.OneCenter.CIPAuthoritativeSparseScheduleConformance

/-! A complete atomic-number tie determines the real/duplicate slots when
degree-one atoms are distinguishable by element on the physical graph. -/
namespace TetraStereo.Engine.RingValenceRankTotal
open OneCenter RawMolecule RingValenceLeaves RingDonorCentroid RingRawForkExchange RingAuxiliaryClosureChoice
open private RingAlkeneAuxiliary.component? RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children
  RingAlkeneAuxiliary.cut RingAlkeneAuxiliary.coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
open private duplicateSlots from TetraStereo.Engine.RingAuxiliaryClosureChoice

private abbrev Rows := List (List CanonicalSourceEntry)
private def Entry (rows : Rows) (a : List Nat) (n : CanonicalBranchNode) : Prop := (a,n) ∈ rows.flatten
private def Support (rows : Rows) (a : List Nat) : Prop := ∃ n, Entry rows a n
private def plain (m : RawMolecule) (n : CanonicalBranchNode) : CIPAtomicLabel := ⟨m.atomZAt n.atom,1⟩

private structure Marked (m : RawMolecule) (many : Nat → Bool) (k : CanonicalBranchKey) : Prop where
  atomic : k.rule1a = mapCanonicalSourceLayers (plain m) k.sourceNodes
  root : Support k.sourceNodes []
  mark : ∀ a n, Entry k.sourceNodes a n →
    (n.forcedLeaf = true ↔ many (m.atomZAt n.atom) = true ∧ ¬Support k.sourceNodes (a ++ [0]))

private theorem child_bound (cs : List CanonicalBranchKey) (child : CanonicalBranchKey) (mem : child ∈ cs) :
    child.sourceNodes.length ≤ canonicalChildLayerCount cs CanonicalBranchKey.sourceNodes := by
  suffices h : ∀ k, max k child.sourceNodes.length ≤ cs.foldl (fun a c => max a c.sourceNodes.length) k from
    by simpa [canonicalChildLayerCount] using h 0
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · intro k
      simp only [List.foldl_cons]
      generalize max k child.sourceNodes.length = start
      clear * - cs start
      induction cs generalizing start with
      | nil => rfl
      | cons c cs ih => exact le_trans (Nat.le_max_left _ _) (ih _)
    · intro k
      exact le_trans (by omega : max k child.sourceNodes.length ≤ max (max k c.sourceNodes.length) child.sourceNodes.length)
        (ih tail _)

private theorem merge_entry (cs : List CanonicalBranchKey) (a : List Nat) (n : CanonicalBranchNode) :
    Entry (mergeCanonicalSourceChildren cs) a n ↔
      ∃ i child tail, cs[i]? = some child ∧ a = i :: tail ∧ Entry child.sourceNodes tail n := by
  simp only [Entry,mergeCanonicalSourceChildren,List.mem_flatten,List.mem_map,
    prefixCanonicalSourceLayer]
  constructor
  · rintro ⟨row,⟨d,_,rfl⟩,member⟩
    obtain ⟨⟨c,i⟩,ci,hit⟩ := List.mem_flatMap.mp member
    obtain ⟨⟨tail,q⟩,hq,eq⟩ := List.mem_map.mp hit
    obtain ⟨ha,hq'⟩ := Prod.mk.inj eq
    change q = n at hq'
    subst q
    refine ⟨i,c,tail,List.mk_mem_zipIdx_iff_getElem?.mp ci,ha.symm,?_⟩
    rw [List.getD_eq_getElem?_getD] at hq
    cases h : c.sourceNodes[d]? with
    | none => simp [h] at hq
    | some r => exact ⟨r,List.mem_of_getElem? h,by simpa [h] using hq⟩
  · rintro ⟨i,c,tail,ci,rfl,row,hr,hq⟩
    obtain ⟨d,hd⟩ := List.mem_iff_getElem?.mp hr
    have bound := child_bound cs c (List.mem_of_getElem? ci)
    refine ⟨_,⟨d,List.mem_range.mpr (lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hd).1 bound),rfl⟩,?_⟩
    exact List.mem_flatMap.mpr ⟨(c,i),List.mk_mem_zipIdx_iff_getElem?.mpr ci,
      List.mem_map.mpr ⟨(tail,n),by simpa [hd] using hq,rfl⟩⟩

private theorem assembled_entry {root : CanonicalBranchKey} {p} (one : root.sourceNodes = [[([],p)]])
    (cs : List CanonicalBranchKey) (a : List Nat) (n : CanonicalBranchNode) :
    Entry (assembleCanonicalBranchKey root cs).sourceNodes a n ↔
      (a = [] ∧ n = p) ∨ ∃ i child tail, cs[i]? = some child ∧ a = i :: tail ∧ Entry child.sourceNodes tail n := by
  change (a,n) ∈ (root.sourceNodes ++ mergeCanonicalSourceChildren cs).flatten ↔ _
  rw [one,List.flatten_append,List.mem_append]
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton,Prod.mk.injEq] using
    or_congr Iff.rfl (merge_entry cs a n)

private theorem assemble_marked {m many root p} {cs : List CanonicalBranchKey}
    (one : root.sourceNodes = [[([],p)]]) (atom : root.rule1a = [[([],plain m p)]])
    (kids : ∀ c ∈ cs, Marked m many c) (top : p.forcedLeaf = (many (m.atomZAt p.atom) && cs.isEmpty)) :
    Marked m many (assembleCanonicalBranchKey root cs) := by
  have entry := assembled_entry one cs
  have inside {i : Nat} {c : CanonicalBranchKey} (ci : cs[i]? = some c) (a : List Nat) :
      Support (assembleCanonicalBranchKey root cs).sourceNodes (i::a) ↔ Support c.sourceNodes a := by
    constructor
    · rintro ⟨n,hn⟩
      rcases (entry _ _).mp hn with ⟨impossible,_⟩ | ⟨j,k,b,hk,h,hn⟩
      · contradiction
      · cases h
        rw [ci] at hk
        cases hk
        exact ⟨_,hn⟩
    · rintro ⟨n,hn⟩
      exact ⟨n,(entry _ _).2 (.inr ⟨i,c,a,ci,rfl,hn⟩)⟩
  constructor
  · change root.rule1a ++ mergeCanonicalAtomicChildren cs =
      mapCanonicalSourceLayers _ (root.sourceNodes ++ mergeCanonicalSourceChildren cs)
    rw [mapCanonicalSourceLayers_append,one,atom,mergeCanonicalAtomicChildren_mapCanonicalSourceLayers cs
      (plain m) (fun c h => (kids c h).atomic)]
    rfl
  · exact ⟨p,(entry _ _).mpr (.inl ⟨rfl,rfl⟩)⟩
  · intro a n hn
    rcases (entry _ _).mp hn with ⟨rfl,rfl⟩ | ⟨i,c,b,ci,rfl,localEntry⟩
    · rw [top,Bool.and_eq_true]
      cases h : cs with
      | nil => simp [Support,assembled_entry one]
      | cons c rest =>
        have occupied := (inside (i := 0) (c := c) (by simp [h]) []).mpr
          (kids c (by simp [h])).root
        rw [h] at occupied
        simp [occupied]
    · exact (kids c (List.mem_of_getElem? ci)).mark b n localEntry |>.trans (and_congr_right fun _ =>
        not_congr (inside ci (b++[0])).symm)

private theorem component_marked {m many t} (decodes : Decodes m many t) (metric : Metric)
    (view : CanonicalSourceTree) (focus : List Nat) (fuel depth : Nat) (back : CanonicalSourceTree)
    {k} (read : key? m metric view focus fuel depth back t = some k) : Marked m many k.constitutional := by
  induction fuel generalizing t depth back k with
  | zero => contradiction
  | succ f ih =>
    obtain ⟨kind,mark,kids⟩ := decodes
    unfold key? RingAlkeneAuxiliary.component? at read
    obtain ⟨ks,built,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨root,key,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    have label : m.canonicalRule1aLabelAuthoritative? (RingAlkeneAuxiliary.source t) =
        some (plain m (RingAlkeneAuxiliary.source t)) := by
      rcases kind with real | ⟨d,tag⟩ <;> simp_all [canonicalRule1aLabelAuthoritative?,plain]
    unfold canonicalRootKeyAuthoritativeWithRule1b? at key
    obtain ⟨z,hz,rest⟩ := Option.bind_eq_some_iff.mp key
    rw [label] at hz
    cases hz
    obtain ⟨_,dist,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    apply assemble_marked (p := RingAlkeneAuxiliary.source t) rfl rfl
    · intro child member
      obtain ⟨ck,sorted,rfl⟩ := List.mem_map.mp member
      have original := (sortCanonicalRule3Keys_perm ks).mem_iff.mp sorted
      obtain ⟨u,mem,childRead⟩ := RingRetainedUnitPass.forOutput built original
      exact ih (kids _ mem) _ _ childRead
    · have len := (CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ built).length_eq
      have sorted := (sortCanonicalRule3Keys_perm ks).length_eq
      have empty {α : Type} (xs : List α) : xs.isEmpty = (xs.length == 0) := by cases xs <;> simp
      simpa only [empty,List.length_map,sorted,← len] using mark

private theorem lex_map {α β γ δ : Type} (cmp : γ → γ → Ordering)
    (f : α → γ) (g : β → γ) (h : α → δ) (j : β → δ)
    (reflects : ∀ x y, cmp (f x) (g y) = .eq → h x = j y) (xs : List α) (ys : List β)
    (eq : List.compareLex cmp (xs.map f) (ys.map g) = .eq) : xs.map h = ys.map j := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [List.compareLex]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases order : cmp (f x) (g y) <;> simp_all [List.compareLex]
      exact ⟨reflects _ _ order,ih _ eq⟩

private def numbers (m : RawMolecule) (rows : Rows) := mapCanonicalSourceLayers (fun n => m.atomZAt n.atom) rows

private theorem same_numbers {m many a b} (left : Marked m many a) (right : Marked m many b)
    (eq : compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a = .eq) :
    numbers m a.sourceNodes = numbers m b.sourceNodes := by
  rw [left.atomic,right.atomic] at eq
  apply lex_map _ _ _ _ _ _ _ _ eq
  intro xs ys order
  apply lex_map _ _ _ _ _ _ _ _ order
  rintro ⟨i,x⟩ ⟨j,y⟩ hit
  have same := compareSparseCanonicalEntry_eq_implies_path_eq _ _ _ hit
  change i = j at same
  subst j
  rw [compareSparseCanonicalEntry_samePath] at hit
  have atom : m.atomZAt x.atom = m.atomZAt y.atom := by
    simpa [plain,compareCIPAtomicLabel,CIPAtomicLabel.effectiveDenominator] using hit
  exact Prod.ext rfl atom

private def recover (many : Nat → Bool) (zs : List (List CanonicalNatEntry)) :=
  let addresses := zs.flatten.map Prod.fst
  zs.map (fun row => row.map (fun e => (e.1, many e.2 && !addresses.contains (e.1 ++ [0]))))

private theorem support_numbers {m rows a} :
    a ∈ ((numbers m rows).flatten.map Prod.fst) ↔ Support rows a := by
  simp only [numbers,mapCanonicalSourceLayers,Support,Entry,List.mem_map,List.mem_flatten]
  constructor
  · rintro ⟨e,⟨_,⟨r,hr,rfl⟩,mem⟩,rfl⟩
    obtain ⟨⟨path,n⟩,hn,rfl⟩ := List.mem_map.mp mem
    exact ⟨n,r,hr,hn⟩
  · rintro ⟨n,r,hr,hn⟩
    exact ⟨_,⟨_,⟨r,hr,rfl⟩,List.mem_map.mpr ⟨(a,n),hn,rfl⟩⟩,rfl⟩

private theorem recover_marks {m many k} (ok : Marked m many k) :
    duplicateSlots k = recover many (numbers m k.sourceNodes) := by
  unfold duplicateSlots recover
  simp only [numbers,mapCanonicalSourceLayers,List.map_map]
  apply List.map_congr_left
  intro row hr
  simp only [Function.comp_apply,List.map_map]
  apply List.map_congr_left
  rintro ⟨a,n⟩ hn
  change (a,n.forcedLeaf) = (a,many (m.atomZAt n.atom) && !((numbers m k.sourceNodes).flatten.map Prod.fst).contains (a++[0]))
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [ok.mark a n (List.mem_flatten.mpr ⟨row,hr,hn⟩)]
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  exact and_congr_right (fun _ => not_congr (List.contains_iff_mem.trans support_numbers).symm)

/-- For the real production cuts, a complete Rule 1a tie forces all sorted
real/duplicate flags to agree, including at arbitrary closure depth. -/
theorem tied_slots {m many t u} (ltree : Decodes m many t) (rtree : Decodes m many u)
    {metric view focus fuel depth back a b}
    (left : key? m metric view focus fuel depth back t = some a)
    (right : key? m metric view focus fuel depth back u = some b)
    (eq : compareSparseCanonicalLayers compareCIPAtomicLabel a.constitutional.rule1a b.constitutional.rule1a = .eq) :
    duplicateSlots a.constitutional = duplicateSlots b.constitutional := by
  have l := component_marked ltree _ _ _ _ _ _ left
  have r := component_marked rtree _ _ _ _ _ _ right
  rw [recover_marks l,recover_marks r,same_numbers l r eq]

private theorem row_marked {m many root path metric view c ks}
    (shapes : ∀ u ∈ c.sides, Decodes m many u)
    (read : keysAt? m root path metric view c = some ks) :
    ∀ entry ∈ ks, Marked m many entry.2 := by
  unfold keysAt? at read
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,all⟩ := Option.bind_eq_some_iff.mp rest
  intro entry mem
  obtain ⟨s,side,built⟩ := RingRetainedUnitPass.forOutput all mem
  obtain ⟨k,read,done⟩ := Option.bind_eq_some_iff.mp built
  cases done
  exact component_marked (shapes s side) _ _ _ _ _ _ read

/-- Rank tables exist at each real site passing the two physical intake
guards of the production four-ligand reader. -/
def SiteRanksTotal (m : RawMolecule) (root : Nat) : Prop :=
    ∃ view, RingAlkeneAuxiliary.coreTree? m root [] = some view ∧
      ∀ (c : Cursor), Reach ⟨view,none⟩ c →
      let n := RingAlkeneAuxiliary.source c.tree
      let path := n.history.reverse.tail
      let ns := m.writtenNeighbors n.atom
      n.provenance = .realAtom →
      (m.atomZAt n.atom == 6 && ns.length == 4 && decide (RingSilentPair.Neighbors m n.atom ns)) = true →
      (c.sides.all (RingAlkeneAuxiliary.donorHead m root path) &&
        decide ((c.sides.map fun s => (RingAlkeneAuxiliary.source s).atom).Perm ns)) = true →
      ∀ metric, ∃ rs, rawRanks? m root path metric = some rs

/-- Raw ranking is total at every physically admitted carbon site of any
admitted all-single graph where atomic number separates degree-one atoms.
The site guards are exactly those of the public four-ligand key reader. -/
theorem raw_ranks_total {m : RawMolecule} (admit : m.StereochemicalAdmissible)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {many} (separated : Separated m many)
    {root} (inRange : root < m.atomCount) :
    SiteRanksTotal m root := by
  obtain ⟨view,actual,criterion⟩ := RingSaturatedComponentTotal.raw_rank_criterion admit single inRange
  refine ⟨view,actual,?_⟩
  intro c route n path ns real first second metric
  obtain ⟨ks,read,iff⟩ := criterion c route real first second metric
  apply iff.mpr
  unfold RingAlkeneAuxiliary.coreTree? at actual
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨_,_,tree⟩ := Option.bind_eq_some_iff.mp rest
  have shapes := every_incidence_decodes admit.1 single separated tree inRange route
  have marks := row_marked shapes read
  intro a ha b hb tied
  rw [recover_marks (marks a ha),recover_marks (marks b hb),same_numbers (marks a ha) (marks b hb) tied]

private theorem raw_order_le_one {m : RawMolecule} (single : ∀ b ∈ m.bonds, b.kind = .single)
    (a v : Nat) : m.bondOrder a v ≤ 1 := by
  have direct (u w : Nat) : m.directedBondOrder u w ≤ 1 :=
    TetraStereo.UniversalProof.NativeChronologicalChildMultiplicity.single_raw_fold_le_one _ single u w 0 (by decide)
  unfold bondOrder
  split <;> first | exact Nat.zero_le _ | exact max_le (direct _ _) (direct _ _)

private theorem incident_card {m : RawMolecule} (admit : m.Admissible)
    (single : ∀ b ∈ m.bonds, b.kind = .single) (a : Fin m.atomCount) :
    m.incidentBondOrderSum a = (Finset.univ.filter (fun b : Fin m.atomCount => 0 < m.bondOrder a b)).card := by
  rw [OrdinaryHydrogenSpellings.Production.native_incident_eq_graph_sum m admit a,
    Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  have scalar (k : Nat) (small : k ≤ 1) : k = (if 0 < k then 1 else 0) := by split_ifs <;> omega
  exact scalar _ (raw_order_le_one single _ _)

private theorem incident_iff {m : RawMolecule} (admit : m.Admissible)
    (single : ∀ b ∈ m.bonds, b.kind = .single) (a : Fin m.atomCount) :
    1 < m.incidentBondOrderSum a ↔ TwoNeighbors m a := by
  let ns := Finset.univ.filter (fun b : Fin m.atomCount => 0 < m.bondOrder a b)
  have count : m.incidentBondOrderSum a = ns.card := incident_card admit single a
  rw [count,Finset.one_lt_card]
  constructor
  · rintro ⟨x,hx,y,hy,ne⟩
    exact ⟨x,y,fun eq => ne (Fin.ext eq),(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2⟩
  · rintro ⟨x,y,ne,hx,hy⟩
    have bound (u : Nat) (h : 0 < m.bondOrder a u) : u < m.atomCount :=
      m.neighbor_lt_atomCount_of_bondOrder_pos admit.1 a u (by rintro rfl; simp [bondOrder] at h) h
    exact ⟨⟨x,bound x hx⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,
      ⟨y,bound y hy⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,fun eq => ne (congrArg Fin.val eq)⟩

open private RingAlkeneConfiguration.supportedBy from TetraStereo.Engine.RingAlkeneConfiguration

/-- The existing full-valence intake itself establishes the separation for
carbon, oxygen, hydrogen, and all four monovalent halogens. -/
theorem supported_separated {m : RawMolecule} (ok : RingAlkeneConfiguration.supported m = true)
    (single : ∀ b ∈ m.bonds, b.kind = .single) : Separated m (fun z => z == 6 || z == 8) := by
  unfold RingAlkeneConfiguration.supported RingAlkeneConfiguration.supportedBy at ok
  simp only [Bool.and_eq_true] at ok
  have admit := (m.stereochemicalAdmissible?_eq_true_iff.mp ok.1.1).1
  intro i hi
  let a := m.atoms[i]'hi
  have lookup : m.atoms[i]? = some a := List.getElem?_eq_getElem hi
  have checked := List.all_eq_true.mp ok.2 (a,i) (List.mk_mem_zipIdx_iff_getElem?.mpr lookup)
  simp only [Bool.and_eq_true] at checked
  have val := checked.2
  rw [← incident_iff admit single ⟨i,hi⟩]
  have get {α : Type} (xs : List α) (j : Nat) : listGet? xs j = xs[j]? := by
    induction xs generalizing j with
    | nil => cases j <;> rfl
    | cons x xs ih => cases j with
      | zero => rfl
      | succ j => exact ih j
  have z : m.atomZAt i = a.element.atomicNumber := by simp [atomZAt,atomAt?,get,lookup]
  rw [z]
  cases e : a.element <;> simp [e,Element.atomicNumber] at val ⊢ <;> omega

/-- At every physically admitted site of the fully written saturated input
class, either closure metric produces a raw constitutional rank table. -/
theorem supported_ranks_total {m : RawMolecule} (ok : RingAlkeneConfiguration.supported m = true)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {root} (inRange : root < m.atomCount) :
    SiteRanksTotal m root := by
  have separated := supported_separated ok single
  unfold RingAlkeneConfiguration.supported RingAlkeneConfiguration.supportedBy at ok
  simp only [Bool.and_eq_true] at ok
  exact raw_ranks_total (m.stereochemicalAdmissible?_eq_true_iff.mp ok.1.1) single separated inRange

/-- On a saturated supported carbon the four written neighbors and all four
unit bond orders follow directly from the physical input. -/
theorem carbon_neighbors {m : RawMolecule} (ok : RingAlkeneConfiguration.supported m = true)
    (single : ∀ b ∈ m.bonds, b.kind = .single) (a : Fin m.atomCount) (carbon : m.atomZAt a = 6) :
    (m.writtenNeighbors a).length = 4 ∧ RingSilentPair.Neighbors m a (m.writtenNeighbors a) := by
  unfold RingAlkeneConfiguration.supported RingAlkeneConfiguration.supportedBy at ok
  simp only [Bool.and_eq_true] at ok
  have admit := m.stereochemicalAdmissible?_eq_true_iff.mp ok.1.1
  obtain ⟨nd,bounds,mem⟩ := WrittenNeighborExact.at m admit.2 a
  let ns := Finset.univ.filter fun b : Fin m.atomCount => 0 < m.bondOrder a b
  have sets : ns.image Fin.val = (m.writtenNeighbors a).toFinset := by
    ext i
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact List.mem_toFinset.mpr ((mem v).mpr (Finset.mem_filter.mp hv).2)
    · intro h
      have hi := List.mem_toFinset.mp h
      let v : Fin m.atomCount := ⟨i,bounds i hi⟩
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem v).mp hi⟩,rfl⟩
  have card := congrArg Finset.card sets
  rw [Finset.card_image_of_injective _ Fin.val_injective,List.toFinset_card_of_nodup nd] at card
  let atom := m.atoms[a.val]'a.isLt
  have lookup : m.atoms[a.val]? = some atom := List.getElem?_eq_getElem a.isLt
  have checked := List.all_eq_true.mp ok.2 (atom,a.val) (List.mk_mem_zipIdx_iff_getElem?.mpr lookup)
  simp only [Bool.and_eq_true] at checked
  have get {α : Type} (xs : List α) (j : Nat) : listGet? xs j = xs[j]? := by
    induction xs generalizing j with
    | nil => cases j <;> rfl
    | cons x xs ih => cases j with
      | zero => rfl
      | succ j => exact ih j
  have z : atom.element.atomicNumber = 6 := by simpa [atomZAt,atomAt?,get,lookup] using carbon
  have elem : atom.element = .C := by cases h : atom.element <;> simp_all [Element.atomicNumber]
  have val := checked.2
  simp only [elem,Bool.and_eq_true,beq_iff_eq] at val
  refine ⟨card.symm.trans ((incident_card admit.1 single a).symm.trans val.1),nd,bounds,?_⟩
  intro b
  have lo := mem b
  have hi := raw_order_le_one single a b
  split_ifs with h
  · have := lo.mp h
    exact Nat.le_antisymm hi this
  · have := mt lo.mpr h
    exact Nat.eq_zero_of_not_pos this

open private tree_root from TetraStereo.Engine.RingRawForkExchange
open private all_sources unit_order from TetraStereo.Engine.RingValenceLeaves
open private single_child from TetraStereo.Engine.RingSaturatedComponentTotal
open private RawMolecule.canonicalChildren_atom_count from TetraStereo.OneCenter.ProductionCIPMultiplicity

/-- Every physical carbon of the supported saturated molecule admits a raw
rank table as the comparison root, with either closure-distance convention. -/
theorem carbon_root_ranks {m : RawMolecule} (ok : RingAlkeneConfiguration.supported m = true)
    (single : ∀ b ∈ m.bonds, b.kind = .single) (a : Fin m.atomCount) (carbon : m.atomZAt a = 6)
    (metric : Metric) : ∃ rs, rawRanks? m a [] metric = some rs := by
  obtain ⟨view,actual,total⟩ := supported_ranks_total ok single a.isLt
  obtain ⟨four,neighbors⟩ := carbon_neighbors ok single a carbon
  unfold RingAlkeneConfiguration.supported RingAlkeneConfiguration.supportedBy at ok
  simp only [Bool.and_eq_true] at ok
  have admit := (m.stereochemicalAdmissible?_eq_true_iff.mp ok.1.1).1
  unfold RingAlkeneAuxiliary.coreTree? at actual
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨_,_,tree⟩ := Option.bind_eq_some_iff.mp rest
  let p := canonicalCenterRoot a
  have src : RingAlkeneAuxiliary.source view = p := tree_root tree
  let sides := RingAlkeneAuxiliary.children view
  have sources : sides.map RingAlkeneAuxiliary.source = m.canonicalChildren p := all_sources tree
  have heads : sides.all (RingAlkeneAuxiliary.donorHead m a []) = true := by
    apply List.all_eq_true.mpr
    intro u hu
    have child : RingAlkeneAuxiliary.source u ∈ m.canonicalChildren p := sources ▸ List.mem_map_of_mem hu
    rcases single_child single child with real | ⟨d,tag⟩
    · simp [RingAlkeneAuxiliary.donorHead,real]
    · obtain ⟨seen,_,ne⟩ := m.canonicalChildren_ringDuplicate_data p _ rfl child d tag
      simp_all [p,canonicalCenterRoot]
  have perm : (sides.map fun u => (RingAlkeneAuxiliary.source u).atom).Perm (m.writtenNeighbors a) := by
    apply List.perm_iff_count.mpr
    intro i
    have count := RawMolecule.canonicalChildren_atom_count m p i rfl admit.1 admit.2 rfl
    have left : (sides.map (fun u => (RingAlkeneAuxiliary.source u).atom)).count i =
        (m.canonicalChildren p).countP (fun q => q.atom == i) := by
      rw [← sources,List.count_eq_countP,List.countP_map,List.countP_map]
      rfl
    rw [left,count]
    have pos : 0 < m.canonicalBondOrder p i ↔ 0 < m.bondOrder a i :=
      ⟨m.canonicalBondOrder_pos_imp_bondOrder_pos p i rfl,
        AuthoritativeCIPValenceBondingNumber.canonicalBondOrder_pos_of_bondOrder_pos m p i⟩
    have bound := unit_order single p i
    change m.canonicalBondOrder p i - (if i = a.val then 1 else 0) = _
    by_cases member : i ∈ m.writtenNeighbors a
    · rw [List.count_eq_one_of_mem neighbors.1 member]
      have edge := neighbors.2.2 ⟨i,neighbors.2.1 _ member⟩
      simp only [if_pos member] at edge
      have away : i ≠ a.val := by rintro rfl; simp [bondOrder] at edge
      rw [if_neg away,Nat.sub_zero]
      exact Nat.le_antisymm bound (pos.mpr (by change m.bondOrder a i = 1 at edge; rw [edge]; decide))
    · rw [List.count_eq_zero_of_not_mem member]
      suffices zero : m.canonicalBondOrder p i = 0 by simp [zero]
      by_contra nonzero
      have edge := pos.mp (Nat.pos_of_ne_zero nonzero)
      have valid := m.neighbor_lt_atomCount_of_bondOrder_pos admit.1 a i
        (by rintro rfl; simp [bondOrder] at edge) edge
      have order := neighbors.2.2 ⟨i,valid⟩
      change m.bondOrder a i = if i ∈ m.writtenNeighbors a then 1 else 0 at order
      rw [if_neg member] at order
      exact (Nat.ne_of_gt edge) order
  have atRoot := total ⟨view,none⟩ .here
  simp only [src,p,canonicalCenterRoot] at atRoot
  apply atRoot trivial (by simp [carbon,four,neighbors]) _ metric
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨heads,perm⟩

end TetraStereo.Engine.RingValenceRankTotal
assert_kernel_only TetraStereo.Engine.RingValenceRankTotal.tied_slots
assert_kernel_only TetraStereo.Engine.RingValenceRankTotal.raw_ranks_total
assert_kernel_only TetraStereo.Engine.RingValenceRankTotal.supported_ranks_total
assert_kernel_only TetraStereo.Engine.RingValenceRankTotal.carbon_neighbors
assert_kernel_only TetraStereo.Engine.RingValenceRankTotal.carbon_root_ranks
