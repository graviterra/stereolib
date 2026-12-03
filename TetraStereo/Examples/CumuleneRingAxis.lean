import TetraStereo.Examples.CumuleneRingReturn

/-! The raw reader emits the duplicate towards the parent before the real
continuation of the axis. Place real children first at each vertex to read
the symbolic cumulene formula without losing either directed copy. -/
namespace TetraStereo.Examples.CumuleneRingFamily.RawTrees
open OneCenter Engine RawMolecule
open private successors row axis_row terminal_row far_row methyl_row seeds from TetraStereo.Examples.CumuleneRingRawTrees
open private start r carbonCount edges run run_edges from TetraStereo.Examples.CumuleneRingFamily
open private Priority.c Priority.h Priority.methyl Priority.axis from TetraStereo.Examples.CumuleneRingFamily

private def core (k : Nat) := RingCoreCopies.joins ((axisVertices k).zip (axisVertices k).tail)
private def axial (v : Nat) : CanonicalBranchNode :=
  ⟨v,v-1,(List.range (v+1)).reverse,.realAtom⟩
private def piCopy (p : CanonicalBranchNode) (v : Nat) : CanonicalBranchNode :=
  ⟨v,p.atom,v::p.history,.multipleBondDuplicate p.depth⟩
private def extend (p : CanonicalBranchNode) (v : Nat) : CanonicalBranchNode :=
  ⟨v,p.atom,v::p.history,.realAtom⟩

private theorem extend_axis (v : Nat) : extend (axial v) (v+1) = axial (v+1) := by
  simp [extend,axial,List.range_succ]

private theorem inside_edge (k u : Nat) (h : u < far k) : core k u (u+1) = true := by
  change RingCoreCopies.joins (edges (run 0 (k+3))) u (u+1) = true
  rw [run_edges 0 (k+2)]
  exact List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨u,List.mem_range.mpr h,rfl⟩,by simp⟩

private theorem core_symm (k u v : Nat) : core k u v = core k v u := by
  unfold core RingCoreCopies.joins
  congr 1
  funext e
  simp [Bool.or_comm]

private theorem outside_edge (k u v : Nat) (hv : far k < v) : core k u v = false := by
  change RingCoreCopies.joins (edges (run 0 (k+3))) u v = false
  rw [run_edges 0 (k+2)]
  simp [RingCoreCopies.joins,beq_iff_eq,far] at hv ⊢
  omega

private theorem on_axis (k v : Nat) (lo : 0 < v) (hi : v < far k) :
    successors k (axial v) = [piCopy (axial v) (v-1),axial (v+1),piCopy (axial v) (v+1)] := by
  rw [← extend_axis]
  have hr := axis_row k v lo hi
  have form (u : Nat) : seeds (u,.double) = [(u,0),(u,1)] := rfl
  simp [successors,axial,CanonicalBranchNode.forcedLeaf,hr,form,piCopy,extend]

/- Put real children first, preserving the order within each of the two
groups. Every occurrence still contributes its nuclear charge and children. -/
mutual
  def realFirst (m : RawMolecule) : CanonicalSourceTree → Priority.Tree
    | .node n cs => .node (m.atomZAt n.atom) (byKind m false cs ++ byKind m true cs)
  def byKind (m : RawMolecule) (leaf : Bool) : CanonicalSourceForest → List Priority.Tree
    | .nil => []
    | .cons (.node n cs) tail =>
      if n.forcedLeaf = leaf then realFirst m (.node n cs) :: byKind m leaf tail else byKind m leaf tail
end

private theorem carbon (k v : Nat) (hv : v < carbonCount k) : (molecule k).atomZAt v = 6 := by
  have bound : carbonCount k ≤ (molecule k).atomCount := by rw [atom_count]; simp [carbonCount,start,r]; omega
  rw [physical_element _ _ (by omega),if_pos hv]

private theorem z_axis (k v : Nat) (hi : v ≤ far k+1) : (molecule k).atomZAt v = 6 := by
  apply carbon
  simp [far,carbonCount,start,r] at hi ⊢
  omega

private theorem unfold_pi (k d : Nat) (p : CanonicalBranchNode) (v : Nat) :
    unfoldRows k d (piCopy p v) = .node (piCopy p v) .nil := by
  cases d <;> simp [unfoldRows,successors,piCopy,CanonicalBranchNode.forcedLeaf,CanonicalSourceForest.ofList]

private theorem root_of_rows (k d : Nat) (p : CanonicalBranchNode) :
    ∃ cs, unfoldRows k d p = .node p cs := by cases d <;> exact ⟨_,rfl⟩

private def readAxis (k : Nat) (once : Nat → Nat → Bool) (d v : Nat) :=
  realFirst (molecule k) (RingCoreCopies.project (core k) once (unfoldRows k d (axial v)))

/-- At an internal carbon the two tests are independent. The backward copy
is controlled by the incoming edge and the forward copy by the outgoing edge. -/
private theorem read_axis_step (k d v : Nat) (once : Nat → Nat → Bool) (lo : 0 < v) (hi : v < far k) :
    readAxis k once (d+1) v =
      Priority.c ([readAxis k once d (v+1)] ++ (if once v (v-1) then [] else [Priority.c []]) ++
       (if once v (v+1) then [] else [Priority.c []])) := by
  obtain ⟨cs,hcs⟩ := root_of_rows k d (axial (v+1))
  have fwd := inside_edge k v hi
  have back : core k v (v-1) = true := by
    rw [core_symm]
    convert inside_edge k (v-1) (by omega) using 1
    congr 1; omega
  unfold readAxis
  rw [unfoldRows,on_axis k v lo hi]
  simp only [List.map_cons,List.map_nil,unfold_pi,hcs,CanonicalSourceForest.ofList,RingCoreCopies.project]
  cases a : once v (v-1) <;> cases b : once v (v+1) <;>
    simp [RingCoreCopies.projectForest,piCopy,axial,fwd,back,a,b,byKind,realFirst,CanonicalBranchNode.forcedLeaf,
      Priority.c,z_axis k v (by omega),z_axis k (v-1) (by omega),z_axis k (v+1) (by omega)]

open private heavyRow hydrogenRow armSlots slots edgeSlot incident edge headH tailH pairRow
  hydrogenBondsAt from TetraStereo.Examples.CumuleneRingRawTrees
open private fork TetraStereo.Examples.CumuleneRingFamily.donor from TetraStereo.Examples.CumuleneRingFamily

private theorem head_hydrogen (k e : Nat) (h : e < 5) :
    row k (carbonCount k+e) =
      [(if e=0 then far k else if e=1 then TetraStereo.Examples.CumuleneRingFamily.donor k else far k+1,.single)] := by
  interval_cases e <;>
    simp (config := {maxSteps := 100000}) (disch := omega) [if_neg,List.filterMap_cons,row,
      heavyRow,armSlots,slots,edgeSlot,incident,edge,hydrogenRow,hydrogenBondsAt,headH,tailH,pairRow,
      start,r,carbonCount,TetraStereo.Examples.CumuleneRingFamily.donor,fork,far,Nat.add_assoc]

private theorem one_seed (v : Nat) : seeds (v,.single) = [(v,0)] := rfl
private theorem two_seeds (v : Nat) : seeds (v,.double) = [(v,0),(v,1)] := rfl

private theorem leaf_of_row (k d : Nat) (p : CanonicalBranchNode)
    (hr : row k p.atom = [(p.parent,.single)]) : unfoldRows k d p = .node p .nil := by
  cases d with
  | zero => rfl
  | succ d =>
    have empty : successors k p = [] := by
      cases b : p.forcedLeaf <;> simp [successors,b,hr,one_seed]
    simp [unfoldRows,empty,CanonicalSourceForest.ofList]

private theorem z_head (k e : Nat) (h : e < 5) : (molecule k).atomZAt (carbonCount k+e) = 1 := by
  have bound : carbonCount k+e < (molecule k).atomCount := by rw [atom_count]; simp [carbonCount,start,r]; omega
  simp [physical_element _ _ bound]

private abbrev met (k : Nat) := extend (axial (far k)) (far k+1)
private theorem far_below (k : Nat) : far k+1 < carbonCount k := by simp [far,carbonCount,start,r]; omega

private theorem far_step (k : Nat) :
    successors k (axial (far k)) = [piCopy (axial (far k)) (far k-1),met k,extend (axial (far k)) (carbonCount k)] := by
  have high := far_below k
  simp [successors,axial,CanonicalBranchNode.forcedLeaf,far_row,one_seed,two_seeds,piCopy,met,extend]
  omega

private theorem methyl_step (k : Nat) :
    successors k (met k) = [extend (met k) (carbonCount k+2),extend (met k) (carbonCount k+3),
      extend (met k) (carbonCount k+4)] := by
  have high := far_below k
  simp (disch := omega) [successors,met,extend,axial,CanonicalBranchNode.forcedLeaf,methyl_row,one_seed,if_neg]

private theorem methyl_tree (k d : Nat) :
    realFirst (molecule k) (unfoldRows k (d+1) (met k)) = Priority.methyl := by
  have leaf (e : Nat) (lo : 2 ≤ e) (hi : e < 5) :
      unfoldRows k d (extend (met k) (carbonCount k+e)) = .node (extend (met k) (carbonCount k+e)) .nil := by
    apply leaf_of_row
    simpa [extend,met,show e ≠ 0 by omega,show e ≠ 1 by omega] using head_hydrogen k e hi
  rw [unfoldRows,methyl_step]
  simp only [List.map_cons,List.map_nil,leaf 2 (by decide) (by decide),leaf 3 (by decide) (by decide),leaf 4 (by decide) (by decide)]
  simp [CanonicalSourceForest.ofList,realFirst,byKind,extend,met,CanonicalBranchNode.forcedLeaf,Priority.methyl,Priority.c,
    Priority.h,z_head k 2 (by decide),z_head k 3 (by decide),z_head k 4 (by decide),z_axis k (far k+1) (by omega)]

private theorem far_tree (k d : Nat) (once : Nat → Nat → Bool) (last : once (far k) (far k-1) = true) :
    readAxis k once (d+2) (far k) = Priority.c [Priority.methyl,Priority.h] := by
  have inBack : core k (far k) (far k-1) = true := by
    rw [core_symm]
    convert inside_edge k (far k-1) (by simp [far]) using 1
  have out1 := outside_edge k (far k) (far k+1) (by omega)
  have out2 := outside_edge k (far k) (carbonCount k) (by have := far_below k; omega)
  have hl : unfoldRows k (d+1) (extend (axial (far k)) (carbonCount k)) =
      .node (extend (axial (far k)) (carbonCount k)) .nil := leaf_of_row _ _ _ (head_hydrogen k 0 (by decide))
  obtain ⟨ms,hm⟩ := root_of_rows k (d+1) (met k)
  have mz := methyl_tree k d
  rw [hm] at mz
  unfold readAxis
  rw [unfoldRows,far_step]
  simp only [List.map_cons,List.map_nil,unfold_pi,hl,hm,CanonicalSourceForest.ofList,RingCoreCopies.project]
  simp only [RingCoreCopies.projectForest,piCopy,extend,met,axial,inBack,out1,out2,last,Bool.not_true,
    Bool.not_false,Bool.false_eq_true,if_true,if_false,BEq.rfl,Bool.true_or,Bool.and_true]
  simp [realFirst,byKind,CanonicalBranchNode.forcedLeaf,Priority.c,Priority.h,z_axis k (far k) (by omega)] at mz ⊢
  exact ⟨mz,z_head k 0 (by decide)⟩

/-- Retention bits in traversal order, read from the physical bond predicate. -/
def retention (once : Nat → Nat → Bool) (v : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => (!once v (v+1)) :: retention once (v+1) n

private theorem formula (k n v d : Nat) (once : Nat → Nat → Bool)
    (symm : ∀ a b, once a b = once b a) (last : once (far k) (far k-1) = true)
    (lo : 0 < v) (span : v+n+1 = far k) (room : n+3 ≤ d) :
    readAxis k once d v = Priority.axis (!once v (v-1)) (retention once v n) := by
  induction n generalizing d v with
  | zero =>
    have eq : v+1 = far k := by omega
    have farBack : far k-1 = v := by omega
    have f : once v (v+1) = true := by rw [symm,eq,← farBack]; exact last
    obtain ⟨j,hd⟩ : ∃ j, d = (j+2)+1 := ⟨d-3,by omega⟩
    rw [hd,read_axis_step _ _ _ _ lo (by omega),eq,far_tree _ _ _ last]
    cases b : once v (v-1) <;> simp_all [retention,Priority.axis]
  | succ n ih =>
    obtain ⟨j,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
    rw [read_axis_step _ _ _ _ lo (by omega),ih (v+1) j (by omega) (by omega) (by omega)]
    simp only [retention,Priority.axis,Nat.add_sub_cancel]
    rw [symm (v+1) v]
    cases once v (v+1) <;> cases once v (v-1) <;> rfl

private theorem root_step (k : Nat) :
    successors k (canonicalCenterRoot 0) = [axial 1,piCopy (axial 0) 1,
      extend (axial 0) (start k 0),extend (axial 0) (start k 1)] := by
  simp [successors,canonicalCenterRoot,CanonicalBranchNode.forcedLeaf,terminal_row,one_seed,two_seeds,
    axial,piCopy,extend,start,List.range_succ]

open CumuleneRingFamily.RawTrees (RealPath)

/-- The entire projected physical axis starting at atom 1 has the symbolic
shape for the retention word on its k interior bonds. Both terminal bonds
are counted once. This includes the far methyl and its three hydrogens. -/
theorem axis_from_raw (k : Nat) (once : Nat → Nat → Bool)
    (symm : ∀ a b, once a b = once b a) (first : once 0 1 = true)
    (last : once (far k) (far k-1) = true) :
    ∃ root ray, RingCoreCopies.occurrenceTree? (molecule k) ((molecule k).atomCount+2) (canonicalCenterRoot 0) = some root ∧
      RealPath [1] (RingCoreCopies.project (core k) once root) ray ∧
        realFirst (molecule k) ray = Priority.axis false (retention once 1 k) := by
  let d := (molecule k).atomCount+1
  obtain ⟨cs,hcs⟩ := root_of_rows k d (axial 1)
  have inside := inside_edge k 0 (by simp [far])
  let ray := RingCoreCopies.project (core k) once (unfoldRows k d (axial 1))
  refine ⟨_,ray,raw_tree_eq_unfoldRows _ _ (by rw [atom_count]; omega),?_,?_⟩
  · change RealPath [1] (RingCoreCopies.project _ _ (unfoldRows k (d+1) _)) ray
    rw [unfoldRows,root_step]
    simp only [List.map_cons,List.map_nil,CanonicalSourceForest.ofList,hcs,RingCoreCopies.project]
    simp only [RingCoreCopies.projectForest,canonicalCenterRoot,axial,inside,Bool.not_true,Bool.false_eq_true,if_false]
    dsimp only [ray]
    rw [hcs,RingCoreCopies.project]
    apply RealPath.cons (n := axial 1) _ rfl rfl (RealPath.nil _)
    exact List.mem_cons_self
  · change readAxis k once d 1 = _
    rw [formula k k 1 d once symm last (by omega) (by simp [far]; omega) (by simp [d,atom_count]; omega)]
    simp [symm 1 0,first]

private theorem ret_map (f : Nat → Nat → Bool) (v n : Nat) :
    retention f v n = (List.range n).map (fun i => !f (v+i) (v+i+1)) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp [retention,List.range_succ_eq_map,ih,List.map_map,Function.comp_def]
    intros; congr 1 <;> omega

private def physicalOnce (k : Nat) (s : RingCoreCopies.Edges) :=
  RingCoreCopies.joins ((0,1)::s++[(k+1,k+2)])

private theorem joins_forward (es : RingCoreCopies.Edges) (ordered : ∀ e ∈ es, e.1 < e.2) (a : Nat) :
    RingCoreCopies.joins es a (a+1) = es.contains (a,a+1) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    have lt := ordered (x,y) (by simp)
    have ne : ¬(x=a+1 ∧ y=a) := by dsimp at lt; omega
    apply Bool.eq_iff_iff.mpr
    simp only [RingCoreCopies.joins,List.any_cons,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq, List.contains_iff_mem,List.mem_cons,Prod.mk.injEq] at *
    have tail := ih (fun e he => ordered e (by simp [he]))
    have iffTail := Bool.eq_iff_iff.mp tail
    simp only [List.contains_iff_mem] at iffTail
    tauto

private theorem physical_retention (k : Nat) (s : RingCoreCopies.Edges) (sub : s.Sublist (interior k)) :
    retention (physicalOnce k s) 1 k = (interior k).map (fun e => !s.contains e) := by
  rw [ret_map,(physical_switches k).1,List.map_map]
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  have ascending : ∀ e ∈ ((0,1)::s++[(k+1,k+2)] : RingCoreCopies.Edges), e.1 < e.2 := by
    intro e he
    simp at he
    rcases he with rfl | h | rfl
    · decide
    · have inAll := sub.subset h
      rw [(physical_switches k).1] at inAll
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp inAll
      simp
    · simp
  simp only [physicalOnce,Function.comp_apply,joins_forward _ ascending]
  simp [Nat.add_comm 1 i,show i ≠ k by omega]

/-- The mask used by the molecule experiment is recovered exactly from the
full projected source occurrence for any sublist of physical interior bonds. -/
theorem physical_axis (k : Nat) (s : RingCoreCopies.Edges) (sub : s.Sublist (interior k)) :
    ∃ root ray, RingCoreCopies.occurrenceTree? (molecule k) ((molecule k).atomCount+2) (canonicalCenterRoot 0) = some root ∧
      RealPath [1] (RingCoreCopies.project (core k) (physicalOnce k s) root) ray ∧
      realFirst (molecule k) ray = Priority.axis false ((interior k).map (fun e => !s.contains e)) := by
  have symm (a b) : physicalOnce k s a b = physicalOnce k s b a := by
    unfold physicalOnce RingCoreCopies.joins
    congr 1; funext e; simp [Bool.or_comm]
  have first : physicalOnce k s 0 1 = true := by simp [physicalOnce,RingCoreCopies.joins]
  have last : physicalOnce k s (far k) (far k-1) = true := by
    apply List.any_eq_true.mpr
    exact ⟨(k+1,k+2),by simp,by simp [far]⟩
  simpa only [physical_retention _ _ sub] using axis_from_raw k (physicalOnce k s) symm first last

/-- For words of the same order, a topology-only observer can recover every
retention bit. At each real carbon the child count gives the current bit
once the incoming bit is known. Its first child carries the remaining word. -/
theorem axis_word_injective (a b : List Bool) (back : Bool) (len : a.length = b.length)
    (eq : Priority.axis back a = Priority.axis back b) : a = b := by
  induction a generalizing b back with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have lengths := Nat.succ.inj len
      cases x <;> cases y <;> cases back <;>
        simp [Priority.axis,Priority.c] at eq <;>
        first | contradiction | simp [ih _ _ lengths eq]

end TetraStereo.Examples.CumuleneRingFamily.RawTrees

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.axis_from_raw

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.physical_axis
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.axis_word_injective
