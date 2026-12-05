import PartnerDonorCensus
import PartnerArmAddress
import TetraStereo.Engine.RingComponentCensus

/-! Count the actual addressed donor entries emitted on the two ring arms. -/
namespace PartnerArmDonorRecords
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid RingOccurrenceTreeAgreement
open PartnerRingTopology PartnerDonorBranches PartnerProjectedPaths PartnerMethyleneWalk
open AuthoritativeCIPCursorSupport AuthoritativeCIPMoleculeCursorRanking
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private tetraCandidate armWithDonors? armWithEdge? component? source children cut comparisonRoot?
  from TetraStereo.Engine.RingAlkeneAuxiliary
open private total evaluate_list from TetraStereo.Engine.RingComponentCensus
open private Fits fits_step root_fits zero_impossible later from PartnerComponentTotal
open private lift_walk valid_root from PartnerProjectedPaths
open private bound from PartnerRingTopology
open private base_carbon from PartnerCopyForks
open private advance from TetraStereo.Engine.RingEndocyclicClosure
open private select descend from PartnerMethyleneWalk
open private Label from PartnerCopyCorridor

private def value (m : RawMolecule) (p : CanonicalBranchNode) : Multiset CanonicalBranchNode :=
  if tetraCandidate m p then {p} else 0

private def census (m : RawMolecule) := evaluate (fun p cs => value m p + cs.sum)

private theorem census_step (m : RawMolecule) (t : CanonicalSourceTree) :
    census m t = value m (source t) + ((children t).map (census m)).sum := by
  cases t
  simp [census,evaluate,evaluate_list,source,children]

private theorem after_visit {n once high t} (view : View (molecularGraph n once high) t)
    {fuel} (fits : Fits fuel t) (seen : 2 ∈ (source t).history) :
    census (molecularGraph n once high) t = value (molecularGraph n once high) (source t) := by
  let m := molecularGraph n once high
  induction fuel generalizing t with
  | zero => exact (zero_impossible _ fits).elim
  | succ d ih =>
    obtain ⟨⟨_,_,perm⟩,views⟩ := view_layout view
    have drop (u) (hu : u ∈ children t) : census m u = 0 := by
      have raw := (List.mem_filter.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨u,hu,rfl⟩))).1
      have next : 2 ∈ (source u).history := by rw [m.canonicalChildren_history _ _ raw]; exact .tail _ seen
      rw [ih (views u hu) (((fits_step _ _).mp fits).2 u hu) next]
      unfold value
      split
      next hit =>
        obtain ⟨real,site⟩ := (PartnerDonorCensus.unique_donor ..).mp hit
        exact (real_child_not_mem_history raw real (site ▸ seen)).elim
      next => rfl
    rw [census_step]
    change _ = value m (source t)
    rw [List.map_congr_left drop]; simp [m]

private theorem hydrogen_zero {m t} (one : Label m t 1) (endH : children t = []) : census m t = 0 := by
  rw [census_step,endH]; simp only [List.map_nil,List.sum_nil,add_zero]
  unfold value
  split
  next hit =>
    simp only [tetraCandidate,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hit
    have real := real_of_forcedLeaf_eq_false hit.1.1.1
    simp [Label,canonicalRule1aLabelAuthoritative?,real,hit.1.1.2] at one
  next => rfl

/-- Before the first donor visit, the continuing heavy branch and two
terminal hydrogens exhaust each spacer. After it, history excludes a
second real visit, including on the part of the path that closes the ring. -/
private theorem spine {n once high} (xs : List Nat) {c dst : Cursor}
    (ready : Ready n once high c.tree) (sp : Spacer n (source c.tree).atom)
    (mid : ∀ x ∈ xs, Spacer n x) {fuel} (fit : Fits (fuel+1) c.tree)
    (walk : RingTwoSidedDonors.follow? (xs++[2]) c = some dst) :
    census (molecularGraph n once high) c.tree = {(source dst.tree)} := by
  let m := molecularGraph n once high
  have go {c : Cursor} (ready : Ready n once high c.tree) (sp : Spacer n (source c.tree).atom)
      (fit : Fits (fuel+1) c.tree) (a : Nat) (small : a < 8*n+35) {tail} (walk' : RingTwoSidedDonors.follow? (a::tail) c = some dst) :
      ∃ u, (source u).atom = a ∧ Ready n once high u ∧ Fits (fuel+1) u ∧
        RingTwoSidedDonors.follow? tail (c.enter u) = some dst ∧ census m c.tree = census m u := by
    obtain ⟨u,hu,idU,real,rest⟩ := select walk'
    have heavy := idU.symm ▸ small
    obtain ⟨_,h,j,perm,lh,eh,lj,ej⟩ := step ready sp hu heavy
    have absent : tetraCandidate m (source c.tree) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have site := ((PartnerDonorCensus.unique_donor ..).mp yes).2
      have lo := sp.1
      omega
    refine ⟨u,idU,descend ready hu real heavy,later (((fits_step _ _).mp fit).2 u hu) (by omega),rest,?_⟩
    rw [census_step,(perm.map (census m)).sum_eq]
    simp [value,absent]
    exact ⟨hydrogen_zero lh eh,hydrogen_zero lj ej⟩
  induction xs generalizing c with
  | nil =>
    obtain ⟨u,idU,rd,fitU,rest,eq⟩ := go ready sp fit 2 (by omega) walk
    change some (c.enter u) = some dst at rest
    cases rest
    rw [eq,after_visit rd.view fitU (idU ▸ List.mem_of_head? rd.generated.history_head)]
    have yes := (PartnerDonorCensus.unique_donor n once high (source u)).mpr ⟨rd.real,idU⟩
    simp [value,yes,Cursor.enter]
  | cons a xs ih =>
    have sa := mid a List.mem_cons_self
    have upper := sa.2
    obtain ⟨u,idU,rd,fitU,rest,eq⟩ := go ready sp fit a (by omega) walk
    exact eq.trans (ih rd (idU.symm ▸ sa) (fun x hx => mid x (List.mem_cons_of_mem _ hx)) fitU rest)

private theorem read_key {m : RawMolecule} {t} (labels : MancudeRule1aSupported m) {fuel}
    (fits : Fits fuel t) (depth : Nat) (back : CanonicalSourceTree) :
    ∃ k, component? m (fun _ => representedRule1bObservation) (fun _ _ _ => some none) fuel depth back t none = some k := by
  induction fuel generalizing depth back t with
  | zero => exact (zero_impossible _ fits).elim
  | succ f ih =>
    obtain ⟨seen,kids⟩ := (fits_step _ _).mp fits
    obtain ⟨label,hl⟩ := canonicalRule1aLabelAuthoritative?_exists m labels (source t)
    have index := Rule1bRepresentedAtomObservation.firstNatIndex?_eq_some_of_mem _ (List.mem_reverse.mpr seen)
    have hd : ∃ d, representedRule1bObservation (source t) = some d := by
      cases tag : (source t).provenance <;> simp [representedRule1bObservation,tag] <;> exact index
    obtain ⟨d,hd⟩ := hd
    obtain ⟨k,hk⟩ : ∃ k, m.canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation (source t) true = some k := by
      simp [canonicalRootKeyAuthoritativeWithRule1b?,hl,hd]
    obtain ⟨ks,hks⟩ := CertifiedLocalizedCIPInput.mapM_total_of_forall_exists _ (children t)
      (fun u mem => ih (kids u mem) (depth+1) (cut t u (some back)))
    exact ⟨_,Option.bind_eq_some_iff.mpr ⟨_,hks,Option.bind_eq_some_iff.mpr ⟨_,hk,rfl⟩⟩⟩

private def entries (m : RawMolecule) (ls : List (List CanonicalSourceEntry)) :=
  ls.flatten.filter (fun e => tetraCandidate m e.2)

private theorem collect (m : RawMolecule) (ls : List (List CanonicalSourceEntry)) :
    (((entries m ls).map Prod.snd : List CanonicalBranchNode) : Multiset _) = (ls.map (total (value m))).sum := by
  have layer (l : List CanonicalSourceEntry) :
      (((l.filter (fun e => tetraCandidate m e.2)).map Prod.snd : List CanonicalBranchNode) : Multiset _) =
        total (value m) l := by
    induction l with
    | nil => rfl
    | cons e es ih =>
      cases h : tetraCandidate m e.2 <;> simp [h,total,value] at ih ⊢ <;>
        first | exact ih | exact congrArg (Multiset.cons e.2) ih
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simpa only [entries,List.flatten_cons,List.filter_append,List.map_append,← Multiset.coe_add,
      List.map_cons,List.sum_cons,layer] using congrArg (total (value m) l + ·) ih

def donorNode (n : Nat) (right : Bool) : CanonicalBranchNode :=
  ⟨2,incoming n right,2 :: (arm n right).reverse ++ [0],.realAtom⟩

theorem arm_record (n : Nat) (once high right : Bool) :
    let m := molecularGraph n once high
    ∃ root layers, comparisonRoot? m 0 = some root ∧
      armWithDonors? m (fun _ _ _ => some none) (start n right) root =
        some (layers,[(List.replicate (n+4) 0,donorNode n right)]) := by
  intro m
  have inside := bound n once high
  have admit := PartnerRootTotal.admitted n once high
  obtain ⟨root,built⟩ := PartnerRootTotal.comparison_root n once high 0 inside
  obtain ⟨rid,valid⟩ := valid_root admit.1 inside built
  let c₀ : Cursor := ⟨root,none⟩
  have ready : Ready n once high root := ⟨.original valid,rid ▸ .root,rid ▸ rfl,
    by rw [rid]; simp [canonicalCenterRoot],by rw [rid]; simp [canonicalCenterRoot]⟩
  let xs := List.range' (start n right+1) (n+3)
  have route := (donor_children n once high right).1
  obtain ⟨dst,run,site,_,_⟩ := lift_walk (c := c₀) admit (arm n right ++ [2]) ready.view rid
    (.root (center := 0)) rfl (by simpa [RingChemicalPriority.occurrence?,inside,advance] using route)
  change RingTwoSidedDonors.follow? (start n right :: (xs++[2])) c₀ = some dst at run
  change source dst.tree = donorNode n right at site
  have sel : ∃ u, (children root).filter (fun z => (source z).atom == start n right && !(source z).forcedLeaf) = [u] ∧
      RingTwoSidedDonors.follow? (xs++[2]) (c₀.enter u) = some dst := by
    unfold RingTwoSidedDonors.follow? at run
    split at run <;> try contradiction
    rename_i u eq
    exact ⟨u,by simpa only [Bool.and_comm] using eq,run⟩
  obtain ⟨u,selected,walk⟩ := sel
  have found := List.mem_filter.mp (selected ▸ List.mem_cons_self :
    u ∈ (children root).filter (fun z => (source z).atom == start n right && !(source z).forcedLeaf))
  have idU := eq_of_beq (Bool.and_eq_true_iff.mp found.2).1
  have real := real_of_forcedLeaf_eq_false (by simpa using (Bool.and_eq_true_iff.mp found.2).2)
  have sp : Spacer n (start n right) := by cases right <;> simp [Spacer,start]
  have mid (x) (hx : x ∈ xs) : Spacer n x := by
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp hx
    cases right <;> simp [start] at lo hi <;> constructor <;> omega
  have fits := ((fits_step _ _).mp (root_fits admit.1 inside built)).2 u found.1
  change Fits m.atomCount u at fits
  have fitU : Fits (m.atomCount+2) u := later fits (by omega)
  have upper := sp.2
  have rd : Ready n once high u := descend ready found.1 real (by rw [idU]; omega)
  have pop := spine xs (c := c₀.enter u) rd
    (idU.symm ▸ sp) mid fitU walk
  change census m u = {source dst.tree} at pop
  rw [site] at pop
  obtain ⟨k,read⟩ := read_key (PartnerRootTotal.supported n once high) fitU 1 (cut root u none)
  change component? m (fun _ => representedRule1bObservation) (fun _ _ _ => some none) (m.atomCount+2) 1 (cut root u none) u none = some k at read
  have eq := (collect m k.constitutional.sourceNodes).trans ((RingComponentCensus.compiled_total (value m)
    _ _ _ _ _ _ _ _ _ read).trans pop)
  have one : (entries m k.constitutional.sourceNodes).map Prod.snd = [donorNode n right] :=
    List.perm_singleton.mp (Multiset.coe_eq_coe.mp eq)
  obtain ⟨addr,single⟩ : ∃ addr, entries m k.constitutional.sourceNodes = [(addr,donorNode n right)] := by
    cases h : entries m k.constitutional.sourceNodes with
    | nil => simp [h] at one
    | cons e es =>
      obtain ⟨addr,p⟩ := e
      simp only [h,List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at one
      exact ⟨addr,by rw [one.1,one.2]⟩
  unfold entries at single
  obtain ⟨_,corridor,_⟩ := through (c := c₀.enter u) xs rd (idU.symm ▸ sp) rfl mid (by omega : 2 < 8*n+35) walk
  have tipC : Label m dst.tree 6 := by
    have cz : m.atomZAt 2 = 6 := base_carbon n once high (by dsimp [PartnerHalogenSpheres.alkeneArm]; omega)
    simp [Label,site,donorNode,canonicalRule1aLabelAuthoritative?,cz]
  have mark := PartnerArmAddress.corridor_address corridor tipC read
  have yes := (PartnerDonorCensus.unique_donor n once high (donorNode n right)).mpr ⟨rfl,rfl⟩
  have present : (List.replicate (n+4) 0,donorNode n right) ∈
      k.constitutional.sourceNodes.flatten.filter (fun e => tetraCandidate m e.2) := by
    apply List.mem_filter.mpr
    exact ⟨by simpa [xs,site] using mark,yes⟩
  rw [single] at present
  obtain rfl := (Prod.mk.inj (List.mem_singleton.mp present)).1
  refine ⟨root,k.rule3,built,?_⟩
  simp only [armWithDonors?,armWithEdge?,selected,read,Option.bind_eq_bind,Option.bind_some,single,Option.pure_def]

/-- On the same comparison tree the compiler's two singleton records pass
its address, physical atom and depth test. Each retains its own parent and
history for the following tetrahedral sort. -/
theorem corresponding_records (n : Nat) (once high : Bool) {root}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some root) :
    let read := fun right => armWithDonors? (molecularGraph n once high) (fun _ _ _ => some none) (start n right) root
    ∃ xs ys ax ay nx ny, read false = some (xs,[(ax,nx)]) ∧ read true = some (ys,[(ay,ny)]) ∧
      (ax == ay && nx.atom == ny.atom && nx.depth == ny.depth) = true ∧
      ax = List.replicate (n+4) 0 ∧ nx.depth = n+5 ∧ nx = donorNode n false ∧ ny = donorNode n true := by
  obtain ⟨left,xs,hl,l⟩ := arm_record n once high false
  obtain ⟨right,ys,hr,r⟩ := arm_record n once high true
  rw [built] at hl hr
  cases hl; cases hr
  have depth (side : Bool) : (donorNode n side).depth = n+5 := by
    simp [donorNode,CanonicalBranchNode.depth,arm]
  exact ⟨xs,ys,_,_,_,_,l,r,by rw [depth,depth]; simp [donorNode],rfl,depth false,rfl,rfl⟩

end PartnerArmDonorRecords
assert_kernel_only PartnerArmDonorRecords.arm_record
assert_kernel_only PartnerArmDonorRecords.corresponding_records
