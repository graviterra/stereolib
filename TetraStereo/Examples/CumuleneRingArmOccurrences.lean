import TetraStereo.Examples.CumuleneRingSortedTrees
import TetraStereo.Engine.RingComponentCensus
import TetraStereo.Examples.CumuleneRingDonorCensus

/-! Count actual donor occurrences separately on the two unprojected ring
arms before the public end planner chooses its shared-donor branch. -/
namespace TetraStereo.Examples.CumuleneRingFamily.RawTrees
open OneCenter Engine RawMolecule RingOccurrenceTreeAgreement
open private RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children RingAlkeneAuxiliary.forwardTree
  RingAlkeneAuxiliary.forwardForest RingAlkeneAuxiliary.comparisonRoot? RingAlkeneAuxiliary.tetraCandidate
  from TetraStereo.Engine.RingAlkeneAuxiliary
open private evaluate_ofList from TetraStereo.Engine.RingOccurrenceTreeAgreement
open private RingSourceTreeTransport.forest_related RingSourceTreeTransport.rel_selected RingSourceTreeTransport.matchAtom
  from TetraStereo.Engine.RingSourceTreeTransport
open private start carbonCount path run r TetraStereo.Examples.CumuleneRingFamily.donor from TetraStereo.Examples.CumuleneRingFamily
open private shared successors firstH from TetraStereo.Examples.CumuleneRingRawTrees
open private readRay child hydrogen_leaf arm_bounds from TetraStereo.Examples.CumuleneRingReturn
open private axial piCopy extend root_step from TetraStereo.Examples.CumuleneRingAxis
open private prefixNode nextNode donorNode children_prefix source_rows from TetraStereo.Examples.CumuleneRingDonorTrees
set_option autoImplicit false

private def donorStep (k : Nat) (p : CanonicalBranchNode) (cs : Multiset (Multiset CanonicalBranchNode)) :=
  (if RingAlkeneAuxiliary.tetraCandidate (molecule k) p then {p} else 0) + cs.sum

private abbrev census (k : Nat) := evaluate (donorStep k)

private theorem step_census (k d : Nat) (p : CanonicalBranchNode) :
    census k (unfoldRows k (d+1) p) = (if RingAlkeneAuxiliary.tetraCandidate (molecule k) p then {p} else 0) +
      ((successors k p).map (fun c => census k (unfoldRows k d c))).sum := by
  simp [unfoldRows,census,evaluate,evaluate_ofList,donorStep,List.map_map,Function.comp_def]

private theorem old_children (k : Nat) (p : CanonicalBranchNode) (old : shared k ∈ p.history)
    (c : CanonicalBranchNode) (hc : c ∈ successors k p) :
    shared k ∈ c.history ∧ RingAlkeneAuxiliary.tetraCandidate (molecule k) c = false := by
  unfold successors at hc
  split at hc
  · contradiction
  obtain ⟨⟨v,i⟩,_,rfl⟩ := List.mem_map.mp hc
  constructor
  · exact .tail _ old
  · apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨hr,eq⟩ := (unique_donor _ _).mp hit
    change v = shared k at eq
    subst v
    simp [old] at hr
    split at hr <;> contradiction

private theorem old_tail (k d : Nat) (p : CanonicalBranchNode) (old : shared k ∈ p.history) :
    census k (unfoldRows k d p) = if RingAlkeneAuxiliary.tetraCandidate (molecule k) p then {p} else 0 := by
  induction d generalizing p with
  | zero => simp [census,unfoldRows,evaluate,evaluateForest,donorStep]
  | succ d ih =>
    rw [step_census]
    suffices zero : ((successors k p).map (fun c => census k (unfoldRows k d c))).sum = 0 by simp [zero]
    have drop (q : CanonicalBranchNode) (hq : q ∈ successors k p) : census k (unfoldRows k d q) = 0 := by
      obtain ⟨hist,off⟩ := old_children k p old q hq
      simp [ih q hist,off]
    rw [List.map_congr_left drop]
    simp

private theorem hydrogen_zero (k : Nat) (t : CanonicalSourceTree)
    (leaf : atomicTree (molecule k) (RingAlkeneAuxiliary.forwardTree t) = .node 1 []) : census k t = 0 := by
  obtain ⟨p,cs⟩ := t
  cases cs with
  | nil =>
    have z : (molecule k).atomZAt p.atom = 1 := by simpa [atomicTree,RingAlkeneAuxiliary.forwardTree,RingAlkeneAuxiliary.forwardForest] using leaf
    simp [census,evaluate,evaluateForest,donorStep,RingAlkeneAuxiliary.tetraCandidate,z]
  | cons t rest => simp [atomicTree,RingAlkeneAuxiliary.forwardTree,RingAlkeneAuxiliary.forwardForest] at leaf

private theorem spine_census (k i j n d : Nat) (arm : i<2) (len : j+n=k+2) :
    census k (unfoldRows k (d+n+1) (prefixNode k i j)) = {donorNode k i} := by
  have idx : j ≤ k+2 := by omega
  have ⟨lo,hi⟩ := arm_bounds k i j arm idx
  have off : RingAlkeneAuxiliary.tetraCandidate (molecule k) (prefixNode k i j) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have eq := ((unique_donor _ _).mp hit).2
    simp [prefixNode,sharedDonor,TetraStereo.Examples.CumuleneRingFamily.donor,start] at eq
    omega
  have hh (f e : Nat) (bound : e<2) : census k (unfoldRows k f (child (prefixNode k i j) (firstH k (start k i+j)+e))) = 0 :=
    hydrogen_zero k _ (hydrogen_leaf k f (prefixNode k i j) e lo hi bound)
  rw [step_census,children_prefix k i j arm idx]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,off,Bool.false_eq_true,if_false,zero_add]
  have h₀ := hh (d+n) 0 (by decide)
  have h₁ := hh (d+n) 1 (by decide)
  change census k (unfoldRows k (d+n) (nextNode k i j)) + (_ + (_ + 0)) = _
  rw [show census k (unfoldRows k (d+n) (child (prefixNode k i j) (firstH k (prefixNode k i j).atom))) = 0 from h₀,
      show census k (unfoldRows k (d+n) (child (prefixNode k i j) (firstH k (prefixNode k i j).atom+1))) = 0 from h₁]
  simp only [add_zero]
  cases n with
  | zero =>
    have eq : j=k+2 := by omega
    rw [nextNode,if_pos eq,old_tail _ _ _ (by simp [donorNode])]
    rw [(unique_donor _ _).2 ⟨rfl,rfl⟩]; rfl
  | succ n =>
    rw [nextNode,if_neg (by omega : j ≠ k+2)]
    exact spine_census k i (j+1) n d arm (by omega)
termination_by n

/-- The tree returned by the production compiler has a unique real child
for either ring arm. Its entire multiset of donor occurrences is the single
node with the physical history used by the tetrahedral sorter. -/
theorem arm_occurrence (k i : Nat) (arm : i < 2) :
    ∃ root t, RingAlkeneAuxiliary.comparisonRoot? (molecule k) 0 = some root ∧
      (RingAlkeneAuxiliary.children root).filter (fun c => (RingAlkeneAuxiliary.source c).atom == start k i &&
        !(RingAlkeneAuxiliary.source c).forcedLeaf) = [t] ∧
      RingSourceTreeTransport.Related (unfoldRows k ((molecule k).atomCount+1) (prefixNode k i 0)) t ∧
      census k t = {donorNode k i} := by
  let d := (molecule k).atomCount+1
  let raw := unfoldRows k (d+1) (canonicalCenterRoot 0)
  let branch := unfoldRows k d (prefixNode k i 0)
  have selection : (RingAlkeneAuxiliary.children raw).filter (RingSourceTreeTransport.matchAtom (start k i)) = [branch] := by
    have node (j : Nat) : extend (axial 0) (start k j) = prefixNode k j 0 := by
      simp [extend,axial,prefixNode,run]
    simp only [raw,branch,unfoldRows,root_step,List.map_cons,List.map_nil,node,RingAlkeneAuxiliary.children,
      CanonicalSourceForest.toList_ofList]
    have either : i=0 ∨ i=1 := by omega
    rcases either with rfl | rfl <;>
      simp (disch := omega) [List.filter_cons,if_neg,RingSourceTreeTransport.matchAtom,source_rows,axial,piCopy,
        prefixNode,CanonicalBranchNode.forcedLeaf,start,r]
  obtain ⟨root,read,obs⟩ := sorted_raw_tree k 0 (by rw [atom_count]; omega)
  have rel : RingSourceTreeTransport.Related raw root := (obs _).symm
  obtain ⟨t,sel,same,_,_⟩ := RingSourceTreeTransport.rel_selected (RingSourceTreeTransport.forest_related rel).2 selection
  have pred : RingSourceTreeTransport.matchAtom (start k i) = _ := funext (fun c =>
    Bool.and_comm (!(RingAlkeneAuxiliary.source c).forcedLeaf) ((RingAlkeneAuxiliary.source c).atom == start k i))
  refine ⟨root,t,read,by rwa [pred] at sel,same,?_⟩
  change evaluate (donorStep k) t = _
  rw [← RingSourceTreeTransport.observations same (donorStep k)]
  have enough : d = (d-(k+3))+(k+2)+1 := by dsimp [d]; rw [atom_count]; omega
  unfold branch
  conv => lhs; arg 2; arg 2; rw [enough]
  exact spine_census k i 0 (k+2) (d-(k+3)) arm (by omega)

open AuthoritativeCIPMoleculeCursorRanking
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private root_key compile from TetraStereo.Examples.CumuleneRingSortedTrees
open private RingAlkeneAuxiliary.component? RingAlkeneAuxiliary.cut RingAlkeneAuxiliary.armWithEdge?
  RingAlkeneAuxiliary.armWithDonors? from TetraStereo.Engine.RingAlkeneAuxiliary

private theorem arm_generated (k i : Nat) (arm : i<2) :
    CanonicalCenterTreeNode (molecule k) 0 (prefixNode k i 0) := by
  apply CanonicalCenterTreeNode.child CanonicalCenterTreeNode.root
  rw [children_eq,root_step]
  have either : i=0 ∨ i=1 := by omega
  rcases either with rfl | rfl
  · exact List.Mem.tail _ (.tail _ (.head _))
  · exact List.Mem.tail _ (.tail _ (.tail _ (.head _)))

private theorem successful_map {α β : Type} (xs : List α) (f : α → Option β)
    (ok : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,h⟩ := ok x (.head _)
    obtain ⟨ys,t⟩ := ih (fun a ha => ok a (.tail _ ha))
    exact ⟨y::ys,by simp [List.mapM_cons,h,t]⟩

private theorem complete_component (k fuel : Nat) (p : CanonicalBranchNode) (gen : CanonicalCenterTreeNode (molecule k) 0 p)
    (t back : CanonicalSourceTree) (depth : Nat)
    (rel : RingSourceTreeTransport.Related (unfoldRows k fuel p) t) :
    ∃ key, RingAlkeneAuxiliary.component? (molecule k) (fun _ => representedRule1bObservation)
      (fun _ _ _ => some none) (fuel+1) depth back t none = some key := by
  obtain ⟨src,kids⟩ := RingSourceTreeTransport.forest_related rel
  rw [source_rows] at src
  obtain ⟨root,base,_⟩ := root_key k 0 p gen true
  rw [src] at base
  cases fuel with
  | zero =>
    have nil : RingAlkeneAuxiliary.children t = [] := by
      have len := kids.length_eq
      exact List.length_eq_zero_iff.mp (by simpa [unfoldRows,RingAlkeneAuxiliary.children,CanonicalSourceForest.toList] using len.symm)
    simp [RingAlkeneAuxiliary.component?,nil,base]
  | succ d =>
    have ok (u : CanonicalSourceTree) (hu : u ∈ RingAlkeneAuxiliary.children t) :
        ∃ key, RingAlkeneAuxiliary.component? (molecule k) (fun _ => representedRule1bObservation)
          (fun _ _ _ => some none) (d+1) (depth+1) (RingAlkeneAuxiliary.cut t u (some back)) u none = some key := by
      have mem := kids.mem_iff.mpr (List.mem_map_of_mem (f := RingSourceTreeTransport.canonical) hu)
      simp only [unfoldRows,RingAlkeneAuxiliary.children,CanonicalSourceForest.toList_ofList,List.map_map,List.mem_map] at mem
      obtain ⟨q,hq,eq⟩ := mem
      exact complete_component k d q (.child gen ((children_eq k p) ▸ hq)) u _ _ eq
    obtain ⟨ks,hks⟩ := successful_map _ _ ok
    rw [RingAlkeneAuxiliary.component?]
    simp only [Option.bind_eq_bind,Option.bind_some,hks,base]
    exact ⟨_,rfl⟩
termination_by fuel

open private RingComponentCensus.total RingComponentCensus.evaluate_list from TetraStereo.Engine.RingComponentCensus

private def candidateValue (k : Nat) (p : CanonicalBranchNode) : Multiset CanonicalBranchNode :=
  if RingAlkeneAuxiliary.tetraCandidate (molecule k) p then {p} else 0

private def donorEntries (k : Nat) (ls : List (List CanonicalSourceEntry)) :=
  ls.flatten.filter (fun e => RingAlkeneAuxiliary.tetraCandidate (molecule k) e.2)

private theorem filtered_total (k : Nat) (ls : List (List CanonicalSourceEntry)) :
    (((donorEntries k ls).map Prod.snd : List CanonicalBranchNode) : Multiset CanonicalBranchNode) =
      (ls.map (RingComponentCensus.total (candidateValue k))).sum := by
  have layer (l : List CanonicalSourceEntry) :
      (((l.filter (fun e => RingAlkeneAuxiliary.tetraCandidate (molecule k) e.2)).map Prod.snd : List CanonicalBranchNode) :
        Multiset CanonicalBranchNode) = RingComponentCensus.total (candidateValue k) l := by
    induction l with
    | nil => rfl
    | cons e es ih =>
      cases h : RingAlkeneAuxiliary.tetraCandidate (molecule k) e.2 <;>
        simp [h,RingComponentCensus.total,candidateValue] at ih ⊢ <;>
        first | exact ih | exact congrArg (Multiset.cons e.2) ih
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simpa only [donorEntries,List.flatten_cons,List.filter_append,List.map_append,← Multiset.coe_add,
      List.map_cons,List.sum_cons,layer] using congrArg (RingComponentCensus.total (candidateValue k) l + ·) ih

/-- The actual arm compiler emits exactly one addressed donor record. Its
atom, provenance, parent and full path history agree with the node passed
to the production tetrahedral sorter. -/
theorem arm_donor_singleton (k i : Nat) (arm : i<2) :
    ∃ root layers addr, RingAlkeneAuxiliary.comparisonRoot? (molecule k) 0 = some root ∧
      RingAlkeneAuxiliary.armWithDonors? (molecule k) (fun _ _ _ => some none) (start k i) root =
        some (layers,[(addr,donorNode k i)]) := by
  obtain ⟨root,t,hr,selected,rel,cnt⟩ := arm_occurrence k i arm
  obtain ⟨key,read⟩ := complete_component k _ _ (arm_generated k i arm) t (RingAlkeneAuxiliary.cut root t none) 1 rel
  have all := RingComponentCensus.compiled_total (candidateValue k) _ _ _ _ _ _ _ _ _ read
  have eq : (((donorEntries k key.constitutional.sourceNodes).map Prod.snd : List CanonicalBranchNode) :
      Multiset CanonicalBranchNode) = {donorNode k i} :=
    (filtered_total k _).trans (all.trans cnt)
  let sites := donorEntries k key.constitutional.sourceNodes
  have pop : (sites.map Prod.snd).Perm [donorNode k i] := Multiset.coe_eq_coe.mp eq
  have one : sites.map Prod.snd = [donorNode k i] := by simpa using pop
  have extract (xs : List CanonicalSourceEntry) (only : xs.map Prod.snd = [donorNode k i]) :
      ∃ addr, xs = [(addr,donorNode k i)] := by
    cases xs with
    | nil => contradiction
    | cons e es =>
      obtain ⟨addr,n⟩ := e
      simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at only
      exact ⟨addr,by rw [only.1,only.2]⟩
  obtain ⟨addr,single⟩ := extract sites one
  refine ⟨root,key.rule3,addr,hr,?_⟩
  change donorEntries k key.constitutional.sourceNodes = _ at single
  unfold donorEntries at single
  simp only [RingAlkeneAuxiliary.armWithDonors?,RingAlkeneAuxiliary.armWithEdge?,selected,read,Option.bind_eq_bind,Option.bind_some,single,Option.pure_def]


private def blanks (n : Nat) : List (List CanonicalNatEntry) := List.replicate n []
private def heightStep (_ : Nat) (cs : Multiset Nat) := cs.sup+1
private def sourceHeight := evaluate (fun (_ : CanonicalBranchNode) (cs : Multiset Nat) => cs.sup+1)

private theorem merge_blanks (rows : List (List (List CanonicalNatEntry))) (ns : List Nat)
    (perm : rows.Perm (ns.map blanks)) : mergeNatObserved rows = blanks (ns : Multiset Nat).sup := by
  have maxLen (ls : List (List (List CanonicalNatEntry))) (n : Nat) :
      ls.foldl (fun m row => max m row.length) n = max n ((ls.map List.length : List Nat) : Multiset Nat).sup := by
    induction ls generalizing n with
    | nil => simp
    | cons l ls ih => simp [ih,max_assoc]
  have lens : ((rows.map List.length : List Nat) : Multiset Nat) = ns := by
    apply Multiset.coe_eq_coe.mpr
    simpa [blanks,List.map_map,Function.comp_def] using perm.map List.length
  have empty (j : Nat) : rows.zipIdx.flatMap (fun row => prefixCanonicalNatLayer row.2 (row.1.getD j [])) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    rintro ⟨row,i⟩ mem
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp (List.fst_mem_of_mem_zipIdx mem))
    simp [blanks,prefixCanonicalNatLayer,List.getD_eq_getElem?_getD,List.getElem?_replicate]
    split <;> rfl
  simp only [mergeNatObserved,empty,maxLen,lens,Nat.zero_max]
  simp [blanks]

private theorem no_marks (k fuel depth : Nat) (back t : CanonicalSourceTree) (key : CanonicalRule3Key)
    (read : RingAlkeneAuxiliary.component? (molecule k) (fun _ => representedRule1bObservation)
      (fun _ _ _ => some none) fuel depth back t none = some key) : key.rule3 = blanks (sourceHeight t) := by
  induction fuel generalizing depth back t key with
  | zero => contradiction
  | succ d ih =>
    unfold RingAlkeneAuxiliary.component? at read
    obtain ⟨ks,readKids,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rk,_,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    have collect (xs : List CanonicalSourceTree) (ks : List CanonicalRule3Key)
        (ok : xs.mapM (fun u => RingAlkeneAuxiliary.component? (molecule k) (fun _ => representedRule1bObservation)
          (fun _ _ _ => some none) d (depth+1) (RingAlkeneAuxiliary.cut t u (some back)) u none) = some ks) :
        ks.map (·.rule3) = (xs.map sourceHeight).map blanks := by
      induction xs generalizing ks with
      | nil => cases ok; rfl
      | cons u us rest =>
        rw [List.mapM_cons] at ok
        obtain ⟨q,one,tmp⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨qs,etc,done⟩ := Option.bind_eq_some_iff.mp tmp
        cases done
        simp only [List.map_cons,rest _ etc,ih _ _ _ _ one]
    have proj := collect _ _ readKids
    have perm := (sortCanonicalRule3Keys_perm ks).map (·.rule3)
    rw [proj] at perm
    change [] :: mergeNatObserved _ = _
    rw [merge_blanks _ _ perm]
    obtain ⟨p,cs⟩ := t
    simp [sourceHeight,evaluate,RingComponentCensus.evaluate_list,blanks,List.replicate_succ,RingAlkeneAuxiliary.children]

open private armTree arm_shape view from TetraStereo.Examples.CumuleneRingDonorTrees
open private read_fold atomicStep from TetraStereo.Examples.CumuleneRingSortedTrees
open private Priority.stem Priority.walk Priority.Junction.donor Priority.Junction.term from TetraStereo.Examples.CumuleneRingFamily

private def armHeight (k : Nat) :=
  let bs := List.replicate k false
  foldShape heightStep (Priority.stem (k+3) (Priority.walk bs 2 Priority.Junction.donor [Priority.Junction.term]))

private theorem common_height (k i : Nat) (arm : i<2) :
    sourceHeight (unfoldRows k ((molecule k).atomCount+1) (prefixNode k i 0)) = armHeight k := by
  let bs := List.replicate k false
  have len : bs.length = k := by simp [bs]
  let d := 13*k+52
  have budget : (molecule k).atomCount+1 = d+1+(k+2)+1 := by rw [atom_count]; dsimp [d]; omega
  have ok : bs.length+2 < d := by rw [len]; dsimp [d]; omega
  have room : (molecule bs.length).atomCount+1 ≤ d+start bs.length 2 := by rw [len,atom_count]; simp [d,start,r]; omega
  have same := arm_shape bs i d arm ok room heightStep
  rw [len] at same
  rw [budget]
  exact (read_fold k heightStep _).trans same

/-- Both production arm tables have the identical Rule 3 profile, together
with one donor at the arm's physical history. Only its positional address
is left existential here. -/
theorem arm_profile (k i : Nat) (arm : i<2) :
    ∃ root addr, RingAlkeneAuxiliary.comparisonRoot? (molecule k) 0 = some root ∧
      RingAlkeneAuxiliary.armWithDonors? (molecule k) (fun _ _ _ => some none) (start k i) root =
        some (blanks (armHeight k),[(addr,donorNode k i)]) := by
  obtain ⟨root,t,hr,sel,rel,_⟩ := arm_occurrence k i arm
  obtain ⟨key,read⟩ := complete_component k _ _ (arm_generated k i arm) t (RingAlkeneAuxiliary.cut root t none) 1 rel
  have height := RingSourceTreeTransport.observations rel (fun (_ : CanonicalBranchNode) (cs : Multiset Nat) => cs.sup+1)
  have eq : sourceHeight t = armHeight k := height.symm.trans (common_height k i arm)
  have layers := no_marks k _ _ _ _ key read
  rw [eq] at layers
  obtain ⟨r,ls,addr,hr',data⟩ := arm_donor_singleton k i arm
  rw [hr] at hr'
  obtain rfl := Option.some.inj hr'
  refine ⟨root,addr,hr,?_⟩
  simp only [RingAlkeneAuxiliary.armWithDonors?,RingAlkeneAuxiliary.armWithEdge?,sel,read,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq,layers] at data ⊢
  exact ⟨True.intro,data.2⟩

/-- The primary constitutional key and the unprojected production donor-arm
compiler both terminate successfully at either ring incidence for every k. -/
theorem arm_compilers_succeed (k i : Nat) (arm : i<2) :
    (∃ key, RingMonoalkeneReport.key? (molecule k) 0 (start k i) = some key) ∧
    ∃ root data, RingAlkeneAuxiliary.comparisonRoot? (molecule k) 0 = some root ∧
      RingAlkeneAuxiliary.armWithDonors? (molecule k) (fun _ _ _ => some none) (start k i) root = some data := by
  have gen := arm_generated k i arm
  constructor
  · obtain ⟨key,read,ok⟩ := compile k 0 ((molecule k).atomCount+1) (by rw [atom_count]; omega) _ gen (by omega)
    have node : prefixNode k i 0 = canonicalRoot 0 (start k i) := by simp [prefixNode,canonicalRoot,run]
    rw [node] at read
    exact ⟨key,by simp [RingMonoalkeneReport.key?,read,ok]⟩
  · obtain ⟨root,layers,addr,hr,read⟩ := arm_donor_singleton k i arm
    exact ⟨root,_,hr,read⟩


end TetraStereo.Examples.CumuleneRingFamily.RawTrees
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.arm_occurrence

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.arm_compilers_succeed

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.arm_donor_singleton

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.arm_profile
