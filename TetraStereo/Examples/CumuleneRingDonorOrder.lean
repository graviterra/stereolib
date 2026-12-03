import TetraStereo.Examples.CumuleneRingPriorityRefinement
import TetraStereo.Examples.CumuleneRingAdmission

/-! Compute the production tetrahedral order at both physical occurrences
of the shared donor, retaining atom identities throughout sorting. -/
namespace TetraStereo.Examples.CumuleneRingFamily.RawTrees
open OneCenter Engine RawMolecule
open private RingAlkeneAuxiliary.comparisonRoot? RingAlkeneAuxiliary.incidentAt? RingAlkeneAuxiliary.tetraOrderIn?
  RingAlkeneAuxiliary.source RingAlkeneAuxiliary.forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private start carbonCount path r Priority.h from TetraStereo.Examples.CumuleneRingFamily
open private core physicalOnce from TetraStereo.Examples.CumuleneRingAxis
open private neighbors from TetraStereo.Examples.CumuleneRingAdmission
open private shared donor_row from TetraStereo.Examples.CumuleneRingRawTrees
open private view donorNode otherAtom from TetraStereo.Examples.CumuleneRingDonorTrees
open private read_fold atomicStep from TetraStereo.Examples.CumuleneRingSortedTrees
open private source_canonical eval_canonical from TetraStereo.Engine.RingSourceTreeTransport
open private layerStep from TetraStereo.Examples.CumuleneRingLayerKeys
set_option autoImplicit false

private abbrev Row := Nat × RingAlkeneLocality.Layers
private def rowAt (k d : Nat) (t : CanonicalSourceTree) : Row :=
  ((RingAlkeneAuxiliary.source t).atom,
   RingAlkeneLocality.atomicLayers (molecule k) d (RingAlkeneAuxiliary.forwardTree t))
private def rows (k i d : Nat) (bs : List Bool) : List Row :=
  let rays := Priority.donorRays bs
  let make := fun a t => (a,encodeKey (shapeKey t d))
  [make (start k i+(k+2)) rays.incoming,make (otherAtom k i) rays.outgoing,
    make (start k 2) rays.pendant,make (carbonCount k+1) (.node 1 [])]

private theorem labelled_keys (k i d : Nat) (s : RingCoreCopies.Edges) (arm : i<2) (sub : s.Sublist (interior k)) :
    ∃ ys, sortedDonorTrees? k i s = some ys ∧
      (ys.map (rowAt k d)).Perm (rows k i d ((interior k).map (fun e => !s.contains e))) := by
  obtain ⟨a,b,c,h,read,sa,sb,sc,sh,ids⟩ := labelled_raw_donor_trees k i s arm sub
  obtain ⟨ys,hy,rel⟩ := donor_tree_transport k i s _ read
  refine ⟨ys,hy,?_⟩
  let obs := fun t => ((RingAlkeneAuxiliary.source t).atom,
    encodeKey (RingOccurrenceTreeAgreement.evaluate (atomicStep k layerStep) t d))
  have keyEq (t : CanonicalSourceTree) : obs t = rowAt k d t := by
    simp [obs,read_fold,rowAt,atomicLayers_shape,shapeKey]
  have keep (t : CanonicalSourceTree) : obs (RingSourceTreeTransport.canonical t) = obs t := by
    simp [obs,source_canonical,eval_canonical]
  have all := rel.symm.map obs
  simp only [List.map_map,Function.comp_def,keep,keyEq] at all
  apply all.trans
  apply List.Perm.of_eq
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at ids
  have shape := sa layerStep
  unfold view at shape sb sc sh
  simp only [rows,List.map_cons,List.map_nil,rowAt,atomicLayers_shape,shapeKey,shape,sb,sc,sh,
    ids.1,ids.2.1,ids.2.2.1,ids.2.2.2.1]
  rfl

private theorem insert_at {α : Type} (le : α → α → Bool) (a : α) (xs ys : List α)
    (left : ∀ x ∈ xs, le a x = false) (right : ∀ y ∈ ys, le a y = true) :
    insertDescBy le a (xs++ys) = xs++a::ys := by
  induction xs with
  | nil => cases ys with
    | nil => rfl
    | cons b ys => simp [insertDescBy,right]
  | cons x xs ih =>
    simp [insertDescBy,left x (by simp),ih (fun t ht => left t (by simp [ht]))]

/-- Insertion sort recovers a prescribed strict total order on the entries
actually present. No global totality assumption on the Boolean test is needed. -/
private theorem recover_sort {α : Type} (le : α → α → Bool) (xs ys : List α) (perm : xs.Perm ys)
    (order : ys.Pairwise (fun a b => le a b = true ∧ le b a = false)) : sortDescBy le xs = ys := by
  induction xs generalizing ys with
  | nil => obtain rfl := List.Perm.nil_eq perm; rfl
  | cons x xs ih =>
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (perm.mem_iff.mp List.mem_cons_self)
    obtain ⟨ll,rr,lr⟩ := List.pairwise_append.mp order
    obtain ⟨xr,rr⟩ := List.pairwise_cons.mp rr
    have sub := (perm.trans List.perm_middle).cons_inv
    rw [sortDescBy,ih _ sub (List.pairwise_append.mpr ⟨ll,rr,fun a ha b hb => lr _ ha _ (.tail _ hb)⟩)]
    exact insert_at _ _ _ _ (fun a ha => (lr _ ha _ (.head _)).2) (fun a ha => (xr _ ha).1)

private abbrev cmp := compareSparseCanonicalLayers compareCIPAtomicLabel
private abbrev leRow (a b : Row) := cmp a.2 b.2 != .lt
private def decode (xs : List Row) : Option (List Nat) := do
  let [a,b,c,d] := sortDescBy leRow xs | none
  guard (cmp a.2 b.2 == .gt && cmp b.2 c.2 == .gt && cmp c.2 d.2 == .gt)
  return [a.1,b.1,c.1,d.1]

private def Senior (a b : Row) := cmp a.2 b.2 = .gt ∧ cmp b.2 a.2 = .lt
private theorem compare_back (a b : NuclearKey) :
    cmp (encodeKey b) (encodeKey a) = (cmp (encodeKey a) (encodeKey b)).swap := by
  let natCmp := compareSparseCanonicalLayers (compare : Nat → Nat → Ordering)
  haveI : Std.TransCmp natCmp := by
    unfold natCmp compareSparseCanonicalLayers compareSparseCanonicalLayer compareSparseCanonicalEntry compareCanonicalPath
    infer_instance
  simp only [cmp,compare_encoded]
  exact Std.OrientedCmp.eq_swap (cmp := natCmp)

private theorem decode_strict (a b c h : Row) (xs : List Row) (perm : xs.Perm [a,b,c,h])
    (ab : Senior a b) (ac : Senior a c) (ah : Senior a h) (bc : Senior b c) (bh : Senior b h)
    (ch : Senior c h) : decode xs = some [a.1,b.1,c.1,h.1] := by
  have ordered : [a,b,c,h].Pairwise Senior := by simp [List.pairwise_cons,ab,ac,ah,bc,bh,ch]
  have sorted := recover_sort leRow _ _ perm (ordered.imp (fun {x y} h => by simp [leRow,h.1,h.2]))
  simp [decode,sorted,ab.1,bc.1,ch.1]

private def physicalOrder (k i : Nat) (retained : Bool) : List Nat :=
  let back := start k i + (k+2)
  let side := start k 2
  if retained then [back,side,otherAtom k i,carbonCount k+1] else [side,back,otherAtom k i,carbonCount k+1]

private theorem decode_rows (k i d : Nat) (bs : List Bool) (xs : List Row)
    (perm : xs.Perm (rows k i d bs)) (room : 4*bs.length+15 ≤ d) :
    decode xs = some (physicalOrder k i (bs.contains true)) := by
  let rays := Priority.donorRays bs
  let make := fun (id : Nat) (t : Priority.Tree) => (id,encodeKey (shapeKey t d))
  let a := make (start k i+(k+2)) rays.incoming
  let b := make (start k 2) rays.pendant
  let c := make (otherAtom k i) rays.outgoing
  let h := make (carbonCount k+1) (.node 1 [])
  change xs.Perm [a,c,b,h] at perm
  obtain ⟨ab,ac,bc,ah,bh,ch⟩ := donor_key_priorities bs d room
  have senior (id jt : Nat) (t u : Priority.Tree) (hi : cmp (make id t).2 (make jt u).2 = .gt) :
      Senior (make id t) (make jt u) := ⟨hi,(compare_back _ _).trans (congrArg Ordering.swap hi)⟩
  have ac' : Senior a c := senior _ _ _ _ ac
  have bc' : Senior b c := senior _ _ _ _ bc
  have ah' : Senior a h := senior _ _ _ _ ah
  have bh' : Senior b h := senior _ _ _ _ bh
  have ch' : Senior c h := senior _ _ _ _ ch
  have p : xs.Perm [a,b,c,h] := perm.trans ((List.Perm.swap _ _ _).cons _)
  cases flag : bs.contains true with
  | true =>
    simp only [flag,if_true] at ab
    exact decode_strict a b c h xs p (senior _ _ _ _ ab) ac' ah' bc' bh' ch'
  | false =>
    simp only [flag,Bool.false_eq_true,if_false] at ab
    have rev : cmp b.2 a.2 = .gt := (compare_back _ _).trans (congrArg Ordering.swap ab)
    exact decode_strict b a c h xs (p.trans (List.Perm.swap _ _ _)) (senior _ _ _ _ rev) bc' bh' ac' ah' ch'

/-- The production order at the shared-donor history on either ring arm.
Both the selected atom numbers and the four strictness checks are included. -/
theorem donor_order (k i : Nat) (s : RingCoreCopies.Edges) (arm : i<2) (sub : s.Sublist (interior k)) :
    let m := molecule k
    let retained := ((interior k).map (fun e => !s.contains e)).contains true
    (do let root ← RingAlkeneAuxiliary.comparisonRoot? m 0
        RingAlkeneAuxiliary.tetraOrderIn? m (RingCoreCopies.project (core k) (physicalOnce k s) root) (donorNode k i))
      = some (physicalOrder k i retained) := by
  let d := 2*(molecule k).atomCount+3
  let bs := (interior k).map (fun e => !s.contains e)
  obtain ⟨ys,read,perm⟩ := labelled_keys k i d s arm sub
  have size : bs.length = k := by simp [bs,(physical_switches k).1]
  have sorted := decode_rows k i d bs _ perm (by rw [size]; dsimp [d]; rw [atom_count]; omega)
  unfold sortedDonorTrees? at read
  obtain ⟨root,hr,hrays⟩ := Option.bind_eq_some_iff.mp read
  simp only [hr,Option.bind_eq_bind,Option.bind_some]
  have route : (donorNode k i).history.reverse.tail = path k i ++ [shared k] := by simp [donorNode]
  unfold RingAlkeneAuxiliary.tetraOrderIn?
  rw [route,hrays]
  exact sorted


private theorem mask_test (k : Nat) (s : RingCoreCopies.Edges) (sub : s.Sublist (interior k)) :
    ((interior k).map (fun e => !s.contains e)).contains true = !(s == interior k) := by
  have distinct : (interior k).Nodup := by
    rw [(physical_switches k).1]
    exact List.nodup_range.map (fun x y h => by simpa using congrArg Prod.fst h)
  have full : (∀ e ∈ interior k, e ∈ s) ↔ s = interior k := by
    constructor
    · intro incl
      apply sub.eq_of_length_le
      have card := Finset.card_le_card (show (interior k).toFinset ⊆ s.toFinset from fun _ he => List.mem_toFinset.mpr (incl _ (List.mem_toFinset.mp he)))
      simpa [List.toFinset_card_of_nodup distinct,List.toFinset_card_of_nodup (distinct.sublist sub)] using card
    · rintro rfl e he; exact he
  apply Bool.eq_iff_iff.mpr
  simp [← full]

/-- The actual tetrahedral sorter returns the written donor neighbours with
opposite parities on the two arms. On arm zero its order is even exactly
when every interior bond is suppressed. -/
theorem donor_sorter_parity (k i : Nat) (s : RingCoreCopies.Edges) (arm : i < 2) (sub : s.Sublist (interior k)) :
    ∃ xs, (do let root ← RingAlkeneAuxiliary.comparisonRoot? (molecule k) 0
              RingAlkeneAuxiliary.tetraOrderIn? (molecule k) (RingCoreCopies.project (core k) (physicalOnce k s) root)
                (donorNode k i)) = some xs ∧
      ((molecule k).writtenNeighbors (shared k)).Perm xs ∧
      permutationIsEven xs = ((s == interior k) != (i == 1)) := by
  have read := donor_order k i s arm sub
  dsimp only at read
  rw [mask_test k s sub] at read
  refine ⟨_,read,?_⟩
  rw [neighbors,donor_row]
  have first : start k 1-1 = start k 0+(k+2) := by simp [start,r]
  have second : start k 2-1 = start k 1+(k+2) := by simp [start,r]; omega
  rw [first,second]
  have arms : i=0 ∨ i=1 := by omega
  rcases arms with rfl | rfl <;> cases full : s == interior k <;>
    simp (disch := omega) [physicalOrder,otherAtom,permutationIsEven,inversionCount,List.filter_cons,
      carbonCount,start,r,List.perm_iff_count,List.count_cons,if_neg,if_pos] <;> intro a <;> omega


end TetraStereo.Examples.CumuleneRingFamily.RawTrees

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.donor_order

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.donor_sorter_parity
