import PartnerForkLabels

/-! Compare the complete Rule 3 keys of the three actual far-fork branches
when the source trees and their directed reads have been materialized. -/
namespace PartnerFarOrder
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open PartnerDepth.Molecules PartnerRingTopology PartnerTetherForks PartnerForkLabels
open private source children component? remoteDistance from TetraStereo.Engine.RingAlkeneAuxiliary
open private duplicate from PartnerTetherForks
open private child realStep expand from TetraStereo.Engine.RingEndocyclicCoreCut
open private edge_zero from RawRingClosure
open private first_row from PartnerForkLabels

private abbrev sideKey (m : RawMolecule) (fuel depth : Nat) (back t : CanonicalSourceTree) :=
  component? m remoteDistance (fun _ _ _ => some none) fuel depth back t none

private theorem growing_carbon (n : Nat) (once high right : Bool) :
    let m := molecularGraph n once high
    let p := realStep (farNode n right) (haloArm n)
    m.canonicalChildren p ≠ [] := by
  let m := molecularGraph n once high
  let a := haloArm n
  let p := realStep (farNode n right) a
  let seg : Segment := ⟨4,a,n+1,none⟩
  have present : seg ∈ segments n := by simp [seg,segments,a,haloArm]
  have bond : (⟨a,a+1,.single⟩ : RawBond) ∈ (skeleton n once high).bonds := by
    rw [heavy_bonds]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨seg,present,(in_segment ..).mpr ⟨rfl,Or.inr (Or.inl ⟨by rfl,by dsimp [seg]; omega,rfl⟩)⟩⟩
  have link : RawRingClosure.Linked m p.atom (a+1) := ⟨_,(skeleton n once high).withExplicitHydrogens_oldBond_mem _ bond,
    by simp [p,realStep,RawBond.connects]⟩
  have seed := edge_zero m p (a+1) link (by dsimp [p,realStep]; omega)
    (by dsimp [p,realStep,farNode,a,haloArm]; omega)
  change m.canonicalChildren p ≠ []
  rw [expand m p rfl]
  exact fun empty => List.not_mem_nil (empty ▸ List.mem_map.mpr ⟨_,seed,rfl⟩ :
    child p (a+1,0) ∈ [])

private theorem source_shape {m : RawMolecule} {p : CanonicalBranchNode} {t : CanonicalSourceTree}
    {f : Nat} (tree : RingCoreCopies.occurrenceTree? m f p = some t) :
    source t = p ∧ (children t = [] ↔ m.canonicalChildren p = []) := by
  cases f with
  | zero =>
    simp only [RingCoreCopies.occurrenceTree?] at tree
    split at tree
    next yes =>
      cases tree
      simp only [source,children,CanonicalSourceForest.toList,true_and,true_iff]
      rcases Bool.or_eq_true_iff.mp yes with forced|terminal
      · simp [canonicalChildren,forced]
      · exact List.isEmpty_iff.mp terminal
    next => contradiction
  | succ f =>
    simp only [RingCoreCopies.occurrenceTree?] at tree
    obtain ⟨xs,built,done⟩ := Option.bind_eq_some_iff.mp tree
    cases done
    have count {α β : Type} (g : α → Option β) (ys : List α) (out : List β)
        (ok : ys.mapM g = some out) : out.length = ys.length := by
      induction ys generalizing out with
      | nil => cases ok; rfl
      | cons y ys ih =>
        rw [List.mapM_cons] at ok
        obtain ⟨b,_,rest⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨bs,hbs,done⟩ := Option.bind_eq_some_iff.mp rest
        cases done
        simp [ih _ hbs]
    have len := count _ _ _ built
    simp only [source,children,CanonicalSourceForest.toList_ofList,List.eq_nil_iff_length_eq_zero,len,and_self]

private theorem read_positive {m : RawMolecule} {f depth : Nat} {back t : CanonicalSourceTree} {k : CanonicalRule3Key}
    (done : sideKey m f depth back t = some k) : 0 < k.constitutional.rule1a.length := by
  cases f with
  | zero => contradiction
  | succ d =>
    unfold sideKey component? at done
    obtain ⟨kids,_,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨r,root,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    unfold canonicalRootKeyAuthoritativeWithRule1b? at root
    cases lab : m.canonicalRule1aLabelAuthoritative? (source t) <;>
      cases dist : remoteDistance depth (source t) <;> simp [lab,dist] at root
    subst r
    simp [assembleCanonicalRule3Key,assembleCanonicalBranchKey]

private theorem read_grows {m : RawMolecule} {f depth : Nat} {back t : CanonicalSourceTree} {k : CanonicalRule3Key}
    (kids : children t ≠ []) (done : sideKey m f depth back t = some k) : 1 < k.constitutional.rule1a.length := by
  cases f with
  | zero => contradiction
  | succ d =>
    unfold sideKey component? at done
    obtain ⟨ks,reads,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨r,root,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    have one : ∃ q ∈ ks, 0 < q.constitutional.rule1a.length := by
      cases cs : children t with
      | nil => contradiction
      | cons c cs =>
        rw [cs,List.mapM_cons] at reads
        obtain ⟨head,readHead,tail⟩ := Option.bind_eq_some_iff.mp reads
        obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp tail
        cases last
        exact ⟨head,List.mem_cons_self,read_positive readHead⟩
    obtain ⟨q,mem,positive⟩ := one
    have inSorted := (sortCanonicalRule3Keys_perm ks).mem_iff.mpr mem
    have inKeys : q.constitutional ∈ (sortCanonicalRule3Keys ks).map CanonicalRule3Key.constitutional :=
      List.mem_map.mpr ⟨q,inSorted,rfl⟩
    have bound (xs : List CanonicalBranchKey) (init : Nat) :
        init ≤ xs.foldl (fun v a => max v a.rule1a.length) init ∧
        (q.constitutional ∈ xs → q.constitutional.rule1a.length ≤ xs.foldl (fun v a => max v a.rule1a.length) init) := by
      induction xs generalizing init with
      | nil => simp
      | cons x xs ih =>
        obtain ⟨le,later⟩ := ih (max init x.rule1a.length)
        refine ⟨(le_max_left ..).trans le,?_⟩
        intro h
        rcases List.mem_cons.mp h with eq|tail
        · subst x
          exact (le_max_right ..).trans le
        · exact later tail
    have cap := (bound _ 0).2 inKeys
    unfold canonicalRootKeyAuthoritativeWithRule1b? at root
    cases lab : m.canonicalRule1aLabelAuthoritative? (source t) <;>
      cases dist : remoteDistance depth (source t) <;> simp [lab,dist] at root
    subst r
    simp only [assembleCanonicalRule3Key,assembleCanonicalBranchKey,mergeCanonicalAtomicChildren,canonicalChildLayerCount,
      List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range]
    exact Nat.lt_add_of_pos_right (positive.trans_le cap)

/-- The growing carbon outranks the terminal parent-edge carbon copy. A
second sphere exists at every length, even when the next atom is chlorine. -/
theorem carbon_before_copy (n : Nat) (high right : Bool) (treeFuel readFuel copyFuel depth copyDepth : Nat)
    (ct : CanonicalSourceTree) (back dupBack : CanonicalSourceTree) (c k : CanonicalRule3Key)
    (tree : RingCoreCopies.occurrenceTree? (molecularGraph n false high) treeFuel
      (realStep (farNode n right) (haloArm n)) = some ct)
    (carbonRead : sideKey (molecularGraph n false high) readFuel depth back ct = some c)
    (copyRead : sideKey (molecularGraph n false high) (copyFuel+1) copyDepth dupBack
      (.node (duplicate (farNode n right) 3) .nil) = some k) : compareCanonicalRule3Keys c k = .gt := by
  obtain ⟨id,shape⟩ := source_shape tree
  have bigger := read_grows (fun h => growing_carbon n false high right (shape.mp h)) carbonRead
  have labs := remote_labels n false high right
  obtain ⟨tail,row⟩ := first_row _ _ _ _ _ 6 _ (id ▸ labs.2.2.1) carbonRead
  have short : k.constitutional.rule1a = [[([],⟨6,1⟩)]] := by
    unfold sideKey component? at copyRead
    obtain ⟨ks,empty,rest⟩ := Option.bind_eq_some_iff.mp copyRead
    simp [children,CanonicalSourceForest.toList] at empty
    subst ks
    obtain ⟨r,root,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    unfold canonicalRootKeyAuthoritativeWithRule1b? at root
    simp only [source,labs.2.1] at root
    cases dist : remoteDistance copyDepth (duplicate (farNode n right) 3) <;> simp [dist] at root
    subst r
    rfl
  cases tail with
  | nil => simp [row] at bigger
  | cons next rest =>
    have strict : compareSparseCanonicalLayers compareRule1aValue (mapCanonicalAtomicLayers c.constitutional.rule1a)
        (mapCanonicalAtomicLayers k.constitutional.rule1a) = .gt := by
      rw [row,short]
      simp [mapCanonicalAtomicLayers,mapCanonicalAtomicLayer,canonicalAtomicEntryValue,compareSparseCanonicalLayers,
        compareSparseCanonicalLayer,compareSparseCanonicalEntry,compareLex,Ordering.byKey,flip,compareCanonicalPath,
        List.compareLex,compareRule1aValue,compareOfLessAndEq]
    simp [compareCanonicalRule3Keys,canonicalRule3Observable,compareCanonicalRule3Observable,
      compareConstitutionalObservable,Ordering.byKey,compareLex,strict]

private theorem lower {a b : CanonicalRule3Key} (gt : compareCanonicalRule3Keys a b = .gt) :
    compareCanonicalRule3Keys b a = .lt := by
  haveI := compareCanonicalRule3Keys_transCmp
  rw [Std.OrientedCmp.eq_swap (cmp := compareCanonicalRule3Keys) (a := b) (b := a),gt]
  rfl

/-- The actual complete-key sorter has a unique order at the neutral far
fork for every length and every incoming order of three successfully read
components. The terminal copy's source is carbon 3. -/
theorem neutral_order (n : Nat) (high right : Bool) (treeFuel f depth : Nat)
    (ot ct ob cb db : CanonicalSourceTree) (o c d : CanonicalRule3Key)
    (oxygen : source ot = realStep (farNode n right) (ether n))
    (carbon : RingCoreCopies.occurrenceTree? (molecularGraph n false high) treeFuel
      (realStep (farNode n right) (haloArm n)) = some ct)
    (oread : sideKey (molecularGraph n false high) (f+1) depth ob ot = some o)
    (cread : sideKey (molecularGraph n false high) (f+1) depth cb ct = some c)
    (dread : sideKey (molecularGraph n false high) (f+1) depth db
      (.node (duplicate (farNode n right) 3) .nil) = some d)
    (ks : List CanonicalRule3Key) (all : ks.Perm [o,c,d]) :
    sortCanonicalRule3Keys ks = [o,c,d] := by
  have oc := far_oxygen_priority n false high right false _ _ _ _ _ _ _ _ _ _ oxygen (source_shape carbon).1 oread cread
  have od := far_oxygen_priority n false high right true _ _ _ _ _ _ _ _ _ _ oxygen rfl oread dread
  have cd := carbon_before_copy n high right _ _ _ _ _ _ _ _ _ _ carbon cread dread
  have perms := List.mem_permutations'.mpr all
  change ks ∈ [[o,c,d],[c,o,d],[c,d,o],[o,d,c],[d,o,c],[d,c,o]] at perms
  simp only [List.mem_cons,List.not_mem_nil,or_false] at perms
  rcases perms with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [sortCanonicalRule3Keys,insertCanonicalRule3Key,oc,od,cd,lower oc,lower od,lower cd]

/-- A single remote bond gives two real outward components. -/
theorem charged_order (n : Nat) (high right : Bool) (f depth : Nat)
    (ot ct ob cb : CanonicalSourceTree) (o c : CanonicalRule3Key)
    (oxygen : source ot = realStep (farNode n right) (ether n))
    (carbon : source ct = realStep (farNode n right) (haloArm n))
    (oread : sideKey (molecularGraph n true high) f depth ob ot = some o)
    (cread : sideKey (molecularGraph n true high) f depth cb ct = some c)
    (ks : List CanonicalRule3Key) (all : ks.Perm [o,c]) :
    sortCanonicalRule3Keys ks = [o,c] := by
  have oc := far_oxygen_priority n true high right false _ _ _ _ _ _ _ _ _ _ oxygen carbon oread cread
  have perms := List.mem_permutations'.mpr all
  change ks ∈ [[o,c],[c,o]] at perms
  simp only [List.mem_cons,List.not_mem_nil,or_false] at perms
  rcases perms with rfl|rfl <;> simp only [sortCanonicalRule3Keys,insertCanonicalRule3Key,oc,lower oc]

end PartnerFarOrder
assert_kernel_only PartnerFarOrder.carbon_before_copy
assert_kernel_only PartnerFarOrder.neutral_order
assert_kernel_only PartnerFarOrder.charged_order
