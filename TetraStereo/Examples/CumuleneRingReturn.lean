import TetraStereo.Examples.CumuleneRingRawTrees

/-! Follow the opposite ring arm from the shared donor to the already visited
terminus. The two H leaves at every subdivision and the final closure are
part of the actual molecular tree. -/
namespace TetraStereo.Examples.CumuleneRingFamily.RawTrees
open OneCenter Engine RawMolecule
open private row heavyRow hydrogenRow armSlots slots edgeSlot incident edge headH tailH pairRow
  hydrogenBondsAt firstH stem_row pathRow startJunction endJunction successors seeds shared
  from TetraStereo.Examples.CumuleneRingRawTrees
open private r start carbonCount fork TetraStereo.Examples.CumuleneRingFamily.donor
  from TetraStereo.Examples.CumuleneRingFamily
open private Priority.stem Priority.c Priority.h Priority.meth from TetraStereo.Examples.CumuleneRingFamily

private theorem paired_h_row (k v e : Nat) (lo : start k 0 ≤ v) (hi : v < start k 4) (he : e < 2) :
    row k (firstH k v+e) = [(v,.single)] := by
  simp only [start,r] at lo hi
  simp (config := {maxSteps := 100000}) (disch := omega) [if_pos,if_neg,List.filterMap_cons,row,heavyRow,armSlots,slots,edgeSlot,
    incident,edge,hydrogenRow,hydrogenBondsAt,headH,tailH,pairRow,firstH,start,r,carbonCount,
    TetraStereo.Examples.CumuleneRingFamily.donor,fork,far,Nat.add_assoc]
  omega

private def child (p : CanonicalBranchNode) (v : Nat) : CanonicalBranchNode :=
  ⟨v,p.atom,v::p.history,if p.history.contains v then .ringDuplicate (canonicalHistoryDistance p v) else .realAtom⟩

private theorem singles (k : Nat) (p : CanonicalBranchNode) (vs : List Nat)
    (hr : row k p.atom = vs.map (·,ParsedBondKind.single)) (real : p.provenance = .realAtom) :
    successors k p = (vs.erase p.parent).map (child p) := by
  have copies : ((vs.map (·,ParsedBondKind.single)).flatMap seeds) = vs.map (·,0) := by
    clear hr
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.map_cons,List.flatMap_cons,ih]; rfl
  have er : (vs.map (·,0)).erase (p.parent,0) = (vs.erase p.parent).map (·,0) := by
    clear copies hr
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      by_cases eq : v=p.parent <;> simp [eq,ih,beq_iff_eq]
  simp only [successors,CanonicalBranchNode.forcedLeaf,real,Bool.false_eq_true,if_false,hr,copies,er,
    List.map_map]
  rfl

open private RingAlkeneAuxiliary.forwardTree RingAlkeneAuxiliary.forwardForest from TetraStereo.Engine.RingAlkeneAuxiliary

/-- Read the nuclear charge at every vertex while retaining all sibling slots. -/
def atomicTree (m : RawMolecule) : Priority.Tree → Priority.Tree
  | .node v cs => .node (m.atomZAt v) (cs.map (atomicTree m))

private theorem forest_ofList (xs : List CanonicalSourceTree) :
    RingAlkeneAuxiliary.forwardForest (.ofList xs) = xs.map RingAlkeneAuxiliary.forwardTree := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (_ :: ·) ih

private def readRay (k d : Nat) (p : CanonicalBranchNode) :=
  atomicTree (molecule k) (RingAlkeneAuxiliary.forwardTree (unfoldRows k d p))

private theorem read_next (k d : Nat) (p : CanonicalBranchNode) :
    readRay k (d+1) p = .node ((molecule k).atomZAt p.atom) ((successors k p).map (readRay k d)) := by
  simp only [readRay,unfoldRows,RingAlkeneAuxiliary.forwardTree,forest_ofList,atomicTree,List.map_map]
  rfl

private theorem read_leaf (k d : Nat) (p : CanonicalBranchNode) (leaf : successors k p = []) :
    readRay k d p = .node ((molecule k).atomZAt p.atom) [] := by
  cases d with
  | zero => simp [readRay,unfoldRows,RingAlkeneAuxiliary.forwardTree,RingAlkeneAuxiliary.forwardForest,atomicTree]
  | succ d => simp [read_next,leaf]

private theorem atom_h (k v e : Nat) (lo : start k 0 ≤ v) (hi : v < start k 4) (he : e < 2) :
    (molecule k).atomZAt (firstH k v+e) = 1 := by
  simp only [start,r] at lo hi
  have bound : firstH k v+e < (molecule k).atomCount := by rw [atom_count]; simp [firstH,carbonCount,start,r]; omega
  rw [physical_element _ _ bound,if_neg (by simp [firstH]; omega)]

private theorem hydrogen_leaf (k d : Nat) (p : CanonicalBranchNode) (e : Nat)
    (lo : start k 0 ≤ p.atom) (hi : p.atom < start k 4) (he : e < 2) :
    readRay k d (child p (firstH k p.atom+e)) = Priority.h := by
  let v := firstH k p.atom+e
  have hz := atom_h k p.atom e lo hi he
  suffices successors k (child p v) = [] by
    rw [read_leaf _ _ _ this]; exact congrArg (fun z => RingEndocyclicCoreCut.Tree.node z []) hz
  by_cases seen : v ∈ p.history
  · simp [successors,child,seen,CanonicalBranchNode.forcedLeaf]
  · have hr := paired_h_row k p.atom e lo hi he
    rw [singles k _ [p.atom] hr (by simp [child,seen])]
    simp [child]

private theorem arm_bounds (k i j : Nat) (arm : i < 2) (idx : j ≤ k+2) :
    start k 0 ≤ start k i+j ∧ start k i+j < start k 4 := by
  interval_cases i <;> (simp [start,r]; try omega)

private theorem return_stem (k i j d : Nat) (p : CanonicalBranchNode)
    (arm : i < 2) (idx : j ≤ k+2) (room : j < d)
    (atom : p.atom = start k i+j)
    (par : p.parent = if j=k+2 then shared k else p.atom+1)
    (real : p.provenance = .realAtom) (rootSeen : 0 ∈ p.history)
    (ahead : ∀ u < j, start k i+u ∉ p.history) :
    readRay k d p = Priority.stem (j+1) (Priority.c []) := by
  have ⟨lo,hi⟩ := arm_bounds k i j arm idx
  rw [← atom] at lo hi
  have zc : (molecule k).atomZAt p.atom = 6 := by
    have hc : p.atom < carbonCount k := by simp [carbonCount]; omega
    have hn : carbonCount k ≤ (molecule k).atomCount := by rw [atom_count]; simp [carbonCount,start,r]; omega
    rw [physical_element _ _ (by omega),if_pos hc]
  let prev := if j=0 then 0 else p.atom-1
  have hr := stem_row k i j (by omega) (by omega) (by omega)
  have hr' : row k p.atom = [prev,p.parent,firstH k p.atom,firstH k p.atom+1].map (·,ParsedBondKind.single) := by
    simpa only [atom,par,prev,pathRow,startJunction,endJunction,if_pos arm] using hr
  have distinct : prev ≠ p.parent := by
    have hs : shared k+1 < start k i := by simp [shared,TetraStereo.Examples.CumuleneRingFamily.donor,start]; omega
    have hp : 0 < shared k := by simp [shared,TetraStereo.Examples.CumuleneRingFamily.donor]
    by_cases h : j = k+2 <;> by_cases h0 : j = 0 <;> simp [prev,par,h,h0] <;> omega
  have next := singles k p _ hr' real
  have children : successors k p = [child p prev,child p (firstH k p.atom),child p (firstH k p.atom+1)] := by
    simpa [distinct,beq_iff_eq] using next
  cases d with
  | zero => omega
  | succ d =>
    rw [read_next,children,zc]
    simp only [List.map_cons,List.map_nil]
    rw [show readRay k d (child p (firstH k p.atom)) = Priority.h from hydrogen_leaf k d p 0 lo hi (by decide),
      hydrogen_leaf k d p 1 lo hi (by decide)]
    change Priority.meth (readRay k d (child p prev)) = Priority.meth _
    apply congrArg Priority.meth
    cases j with
    | zero =>
      have leaf : successors k (child p prev) = [] := by
        simp [prev,successors,child,rootSeen,CanonicalBranchNode.forcedLeaf]
      rw [read_leaf _ _ _ leaf]
      have z := physical_element k 0 (by rw [atom_count]; omega)
      simp [prev,child,Priority.stem,Priority.c,z,carbonCount,start]
    | succ j =>
      have back : prev = start k i+j := by simp [prev,atom]
      have fresh := ahead j (by omega)
      apply return_stem k i j d _ arm (by omega) (by omega)
      · exact back
      · simp [child,back,atom,show j ≠ k+2 by omega,Nat.add_assoc]
      · simp [child,back,fresh]
      · simp [child,rootSeen]
      · intro u hu
        simp [child,back,show u ≠ j by omega,ahead u (by omega)]
termination_by j

/-- An exact path through a materialized source tree. Each ID names a real
occurrence, so a duplicate can never stand in for a missing physical step. -/
inductive RealPath : List Nat → CanonicalSourceTree → CanonicalSourceTree → Prop
  | nil (t) : RealPath [] t t
  | cons {v rest p cs n kids t} : .node n kids ∈ cs.toList →
    n.atom = v → n.provenance = .realAtom → RealPath rest (.node n kids) t →
    RealPath (v::rest) (.node p cs) t

private def SingleAt (k u v : Nat) := (v,ParsedBondKind.single) ∈ row k u

private theorem child_mem (k : Nat) (p : CanonicalBranchNode) (v : Nat) (hv : SingleAt k p.atom v)
    (real : p.provenance = .realAtom) (different : v ≠ p.parent) :
    child p v ∈ successors k p := by
  have cp : (v,0) ∈ (row k p.atom).flatMap seeds :=
    List.mem_flatMap.mpr ⟨(v,.single),hv,by simp [seeds,ParsedBondKind.order]⟩
  have erased := (List.mem_erase_of_ne (l := (row k p.atom).flatMap seeds)
    (show (v,0) ≠ (p.parent,0) by simp [different])).mpr cp
  simp only [successors,CanonicalBranchNode.forcedLeaf,real,Bool.false_eq_true,if_false]
  exact List.mem_map.mpr ⟨(v,0),erased,rfl⟩

open private full_row from TetraStereo.Examples.CumuleneRingRawTrees
open private bonds edges path run run_edges from TetraStereo.Examples.CumuleneRingFamily

private theorem chain_of_bonds (k : Nat) (vs : List Nat)
    (edgesPresent : ∀ e ∈ bonds .single vs, e ∈ (molecule k).bonds) : vs.IsChain (SingleAt k) := by
  induction vs using List.twoStepInduction with
  | nil => exact .nil
  | singleton v => exact .singleton _
  | cons_cons u v tail _ ih =>
    apply List.IsChain.cons_cons
    · have edgeMem := edgesPresent (edge .single u v) (by exact List.mem_cons_self)
      unfold SingleAt
      rw [← full_row]
      exact List.mem_filterMap.mpr ⟨_,edgeMem,by simp [incident,edge]⟩
    · apply ih
      intro e he
      apply edgesPresent
      change e ∈ _ :: bonds .single (v::tail)
      simp [he]

private theorem walk_real (k d : Nat) (p : CanonicalBranchNode) (vs : List Nat)
    (real : p.provenance = .realAtom) (cur : p.atom ∈ p.history) (par : p.parent ∈ p.history)
    (adj : (p.atom::vs).IsChain (SingleAt k)) (nd : vs.Nodup)
    (fresh : ∀ v ∈ vs, v ∉ p.history) (room : vs.length ≤ d) :
    ∃ q, RealPath vs (unfoldRows k d p) (unfoldRows k (d-vs.length) q) ∧
      q.provenance = .realAtom ∧ q.history = vs.reverse ++ p.history ∧
      q.atom = (p.atom::vs).getLast (by simp) ∧ q.parent ∈ q.history := by
  induction vs generalizing d p with
  | nil => exact ⟨p,RealPath.nil _,real,rfl,rfl,par⟩
  | cons v vs ih =>
    cases d with
    | zero => simp at room
    | succ d =>
      have newAtom := fresh v (by simp)
      have different : v ≠ p.parent := fun e => newAtom (e ▸ par)
      have member := child_mem k p v (List.isChain_cons_cons.mp adj).1 real different
      have rchild : (child p v).provenance = .realAtom := by simp [child,newAtom]
      obtain ⟨q,hq,qr,qh,qa⟩ := ih d (child p v) rchild (by simp [child]) (by simp [child,cur])
        (List.isChain_cons_cons.mp adj).2 (List.nodup_cons.mp nd).2
        (by intro x hx; simp [child,show x ≠ v by rintro rfl; exact (List.nodup_cons.mp nd).1 hx,
              fresh x (by simp [hx])]) (by simpa using room)
      refine ⟨q,?_,qr,by simpa [child,List.append_assoc] using qh,qa⟩
      cases ht : unfoldRows k d (child p v) with
      | node n kids =>
        have hn : n = child p v := by cases d <;> simp [unfoldRows] at ht <;> exact ht.1.symm
        subst n
        rw [ht] at hq
        simp only [unfoldRows,List.length_cons,Nat.add_sub_add_right]
        exact .cons (by rw [CanonicalSourceForest.toList_ofList,← ht]; exact List.mem_map_of_mem member) rfl rchild hq

private theorem RealPath.append {xs ys t s u} (h : RealPath xs t s) (f : RealPath ys s u) :
    RealPath (xs++ys) t u := by
  induction h with
  | nil => exact f
  | cons member atom real _ ih => exact .cons member atom real (ih f)

open private donor_row from TetraStereo.Examples.CumuleneRingRawTrees
open private Priority.walk Priority.Junction from TetraStereo.Examples.CumuleneRingFamily

/-- Physical path through one arm, past the donor, and onto its opposite
ring ligand. The indices are the IDs in the original raw atom table. -/
def outgoingPath (k i : Nat) :=
  (path k i ++ [shared k]) ++ [start k (1-i)+(k+2)]

/-- All orders, both orientations, and every suppression word. The full
outgoing subtree of the materialized root is the symbolic donor ray,
including both hydrogens on every methylene and the terminal carbon copy. -/
theorem outgoing_from_raw (bs : List Bool) (i : Nat) (arm : i < 2) :
    let k := bs.length
    ∃ root ray, RingCoreCopies.occurrenceTree? (molecule k) ((molecule k).atomCount+2)
        (canonicalCenterRoot 0) = some root ∧ RealPath (outgoingPath k i) root ray ∧
      atomicTree (molecule k) (RingAlkeneAuxiliary.forwardTree ray) = (Priority.donorRays bs).outgoing := by
  let k := bs.length
  let a := start k (1-i)
  let v := a+(k+2)
  let vs := path k i ++ [shared k]
  let fuel := (molecule k).atomCount+2
  have hi : i ∈ [0,1] := by interval_cases i <;> simp
  obtain ⟨nd,sz,arcs⟩ := (ring_subdivision k).2.2 i hi
  have diff (j : Nat) (hj : j ≤ k+2) : a+j ∉ path k i := by
    intro mem
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp mem
    have := List.mem_range.mp ht
    dsimp [a] at eq
    interval_cases i <;> simp [start,r] at eq this <;> omega
  have low : shared k < a := by simp [shared,TetraStereo.Examples.CumuleneRingFamily.donor,a,start]; omega
  have len : vs.length = k+4 := by simp [vs,sz]
  have depth : fuel = 14*k+57 := by simp [fuel,atom_count,Nat.add_assoc]
  have rootOk : 0 < (molecule k).atomCount := by rw [atom_count]; omega
  have plain : (0::vs).Nodup := nd
  obtain ⟨q,walk,qr,qh,qa,qp⟩ := walk_real k fuel (canonicalCenterRoot 0) vs rfl (by simp [canonicalCenterRoot])
    (by simp [canonicalCenterRoot]) (chain_of_bonds k _ arcs) (List.nodup_cons.mp plain).2
    (by intro x hx; simp [canonicalCenterRoot]; rintro rfl; exact (List.nodup_cons.mp plain).1 hx) (by omega)
  have atom : q.atom = shared k := by simpa [vs] using qa
  have avoid (j : Nat) (hj : j ≤ k+2) : a+j ∉ q.history := by
    have d := diff j hj
    have n : a+j ≠ shared k := by omega
    have z : a ≠ 0 := by omega
    simp [qh,vs,canonicalCenterRoot,d,n,z]
  have av : v ∉ q.history := avoid _ (by omega)
  have parent : v ≠ q.parent := fun eq => av (eq ▸ qp)
  have edgeHere : SingleAt k q.atom v := by
    rw [SingleAt,atom,donor_row]
    change (start k (1-i)+(k+2),ParsedBondKind.single) ∈ _
    interval_cases i <;> (simp [start,r]; try omega)
  have m := child_mem k q v edgeHere qr parent
  let d := fuel-vs.length-1
  have next : fuel-vs.length = d+1 := by dsimp [d]; omega
  have one : RealPath [v] (unfoldRows k (fuel-vs.length) q) (unfoldRows k d (child q v)) := by
    rw [next,unfoldRows]
    cases ht : unfoldRows k d (child q v) with
    | node n cs =>
      have node_eq (f : Nat) (b : CanonicalBranchNode) :
          ∀ n cs, unfoldRows k f b = .node n cs → n = b := by
        cases f <;> simp [unfoldRows]
      have hn := node_eq d (child q v) n cs ht
      subst n
      exact .cons (by rw [CanonicalSourceForest.toList_ofList,← ht]; exact List.mem_map_of_mem m)
        rfl (by simp [child,av]) (.nil _)
  refine ⟨_,_,raw_tree_eq_unfoldRows _ _ rootOk,walk.append one,?_⟩
  change readRay k d (child q v) = Priority.stem (k+3) (Priority.c [])
  apply return_stem k (1-i) (k+2) d _ (by omega) (by omega) (by dsimp [d]; omega) rfl
  · simpa only [if_true] using atom
  · simp [child,av]
  · simp [child,qh,canonicalCenterRoot]
  · intro u hu
    simp [child,v,show u ≠ k+2 by omega,avoid u (by omega),a]

private theorem keep_real_path {a xs p cs ray} (inside once : Nat → Nat → Bool)
    (walk : RealPath (a::xs) (.node p cs) ray) (outside : inside p.atom a = false) :
    RealPath (a::xs) (RingCoreCopies.project inside once (.node p cs)) ray := by
  cases walk with
  | cons member atom real rest =>
    apply RealPath.cons _ atom real rest
    have kept := RingCoreCopies.exterior_forest inside once p cs
    have extMem : _ ∈ RingCoreCopies.exterior inside p cs :=
      List.mem_filter.mpr ⟨member,by simp [atom,outside]⟩
    exact (List.mem_filter.mp (kept ▸ extMem)).1

/-- The outgoing ray is present with the very same source histories even
after production projection. The copy policy can be any predicate at all
on the core bonds. -/
theorem outgoing_projected (bs : List Bool) (i : Nat) (arm : i < 2) (once : Nat → Nat → Bool) :
    let k := bs.length
    let core := (axisVertices k).zip (axisVertices k).tail
    ∃ root ray, RingCoreCopies.occurrenceTree? (molecule k) ((molecule k).atomCount+2)
        (canonicalCenterRoot 0) = some root ∧
      RealPath (outgoingPath k i) (RingCoreCopies.project (RingCoreCopies.joins core) once root) ray ∧
      atomicTree (molecule k) (RingAlkeneAuxiliary.forwardTree ray) = (Priority.donorRays bs).outgoing := by
  let k := bs.length
  obtain ⟨root,ray,read,walk,eq⟩ := outgoing_from_raw bs i arm
  refine ⟨root,ray,read,?_,eq⟩
  have start_path : outgoingPath k i = start k i ::
      ((run (start k i+1) (k+2) ++ [shared k]) ++ [start k (1-i)+(k+2)]) := by
    simp [outgoingPath,path,run,r,List.range_succ_eq_map,List.map_map,Function.comp_def,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    constructor <;> intros <;> omega
  change RealPath (outgoingPath k i) _ _ at walk ⊢
  rw [start_path] at walk ⊢
  cases root with
  | node p cs =>
    apply keep_real_path _ _ walk
    have hn : far k < start k i := by simp [far,start]; omega
    have edges_eq := @run_edges 0 (k+2)
    change RingCoreCopies.joins (edges (run 0 (k+3))) p.atom (start k i) = false
    rw [edges_eq]
    simp [RingCoreCopies.joins,beq_iff_eq,far] at hn ⊢
    omega

end TetraStereo.Examples.CumuleneRingFamily.RawTrees

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.outgoing_from_raw
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.outgoing_projected
