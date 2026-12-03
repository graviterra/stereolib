import TetraStereo.Examples.CumuleneRingAxis
import TetraStereo.Examples.CumuleneRingPendant

/-! Read the four physical rays after moving the comparison to the shared
donor. The zipper moves inside the tree originally rooted at the cumulene
terminus, retaining the visited histories on every forward branch. -/
namespace TetraStereo.Examples.CumuleneRingFamily.RawTrees
open OneCenter Engine RawMolecule
open private RingAlkeneAuxiliary.forwardTree RingAlkeneAuxiliary.forwardForest
  RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children RingAlkeneAuxiliary.cut
  RingAlkeneAuxiliary.incidentAt? from TetraStereo.Engine.RingAlkeneAuxiliary
open private Priority.c Priority.h Priority.meth Priority.stem Priority.move Priority.move_eq_stem
  Priority.pendant Priority.walk Priority.sortedFork Priority.Junction.donor Priority.Junction.term from TetraStereo.Examples.CumuleneRingFamily
open private run path r start fork carbonCount TetraStereo.Examples.CumuleneRingFamily.donor
  from TetraStereo.Examples.CumuleneRingFamily
open private child readRay read_next singles hydrogen_leaf return_stem from TetraStereo.Examples.CumuleneRingReturn
open private row successors shared firstH donor_row stem_row pathRow startJunction endJunction from TetraStereo.Examples.CumuleneRingRawTrees
open private pendant_valid rank from TetraStereo.Examples.CumuleneRingPendant

private def view (k : Nat) (t : CanonicalSourceTree) :=
  atomicTree (molecule k) (RingAlkeneAuxiliary.forwardTree t)

open private forest_ofList from TetraStereo.Examples.CumuleneRingReturn
private theorem view_node (k : Nat) (p : CanonicalBranchNode) (ts : List CanonicalSourceTree) :
    view k (.node p (.ofList ts)) = .node ((molecule k).atomZAt p.atom) (ts.map (view k)) := by
  simp only [view,RingAlkeneAuxiliary.forwardTree,forest_ofList,atomicTree,List.map_map]
  rfl

/-- A corridor is represented in the actual ordered source tree. Its next
real occurrence is unique at each step, and deleting it leaves exactly two
hydrogen subtrees. -/
private inductive Corridor (k : Nat) (tip : CanonicalSourceTree) :
    List Nat → CanonicalSourceTree → Prop
  | stop : Corridor k tip [] tip
  | step {route next p h₁ h₂} :
    (molecule k).atomZAt p.atom = 6 →
    (RingAlkeneAuxiliary.source next).forcedLeaf = false →
    (RingAlkeneAuxiliary.source h₁).atom ≠ (RingAlkeneAuxiliary.source next).atom →
    (RingAlkeneAuxiliary.source h₂).atom ≠ (RingAlkeneAuxiliary.source next).atom →
    view k h₁ = Priority.h → view k h₂ = Priority.h → Corridor k tip route next →
    Corridor k tip ((RingAlkeneAuxiliary.source next).atom::route) (.node p (.ofList [next,h₁,h₂]))

private theorem Corridor.forward {k tip route t} (corr : Corridor k tip route t) :
    view k t = Priority.stem route.length (view k tip) := by
  induction corr with
  | stop => rfl
  | step z _ _ _ a b _ ih => simp [view_node,z,a,b,ih,Priority.stem,Priority.meth,Priority.c]

private theorem Corridor.backward {k tip route t} (corr : Corridor k tip route t) (back : CanonicalSourceTree) :
    ∃ b, RingAlkeneAuxiliary.incidentAt? route (some back) t = some (b :: RingAlkeneAuxiliary.children tip) ∧
      view k b = Priority.stem route.length (view k back) := by
  induction corr generalizing back with
  | stop => exact ⟨back,rfl,rfl⟩
  | @step route next p h₁ h₂ z real d₁ d₂ a b _ ih =>
    let prior := CanonicalSourceTree.node p (.ofList [back,h₁,h₂])
    have cutEq : RingAlkeneAuxiliary.cut (.node p (.ofList [next,h₁,h₂])) next (some back) = prior := by
      simp [prior,RingAlkeneAuxiliary.cut,RingAlkeneAuxiliary.source,RingAlkeneAuxiliary.children]
    have select : ([next,h₁,h₂].filter fun c => !(RingAlkeneAuxiliary.source c).forcedLeaf &&
        (RingAlkeneAuxiliary.source c).atom == (RingAlkeneAuxiliary.source next).atom) = [next] := by
      simp [real,d₁,d₂,beq_iff_eq]
    obtain ⟨b',read,shape⟩ := ih prior
    refine ⟨b',?_,?_⟩
    · simpa only [RingAlkeneAuxiliary.incidentAt?,RingAlkeneAuxiliary.children,CanonicalSourceForest.toList_ofList,
        select,cutEq] using read
    · have prev : view k prior = Priority.meth (view k back) := by simp [prior,view_node,z,a,b,Priority.meth,Priority.c]
      rw [shape,prev,List.length_cons,← Priority.move_eq_stem,← Priority.move_eq_stem (route.length+1)]
      rfl

private def prefixNode (k i j : Nat) : CanonicalBranchNode :=
  ⟨start k i+j,if j=0 then 0 else start k i+j-1,(run (start k i) (j+1)).reverse++[0],.realAtom⟩
private def donorNode (k i : Nat) : CanonicalBranchNode :=
  ⟨shared k,start k i+(k+2),shared k::(path k i).reverse++[0],.realAtom⟩
private def nextNode (k i j : Nat) :=
  if j=k+2 then donorNode k i else prefixNode k i (j+1)

private theorem next_eq (k i j : Nat) :
    let p := prefixNode k i j
    let v := if j=k+2 then shared k else p.atom+1
    child p v = nextNode k i j := by
  have low : shared k < start k i := by simp [shared,TetraStereo.Examples.CumuleneRingFamily.donor,start]; omega
  dsimp only
  by_cases h : j=k+2
  · subst j
    simp [child,prefixNode,nextNode,donorNode,path,r,run,show shared k ≠ 0 by simp [shared,TetraStereo.Examples.CumuleneRingFamily.donor]]
    intro x _; omega
  · simp [nextNode,h,child,prefixNode,run,List.range_succ,Nat.add_assoc]

private theorem children_prefix (k i j : Nat) (arm : i<2) (idx : j ≤ k+2) :
    let p := prefixNode k i j
    successors k p = [nextNode k i j,child p (firstH k p.atom),child p (firstH k p.atom+1)] := by
  let p := prefixNode k i j
  have hr := stem_row k i j (by omega) (by omega) (by omega)
  let next := if j=k+2 then shared k else p.atom+1
  have hrow : row k p.atom = [p.parent,next,firstH k p.atom,firstH k p.atom+1].map (·,ParsedBondKind.single) := by
    simpa [p,next,prefixNode,pathRow,startJunction,endJunction,arm] using hr
  have kids := singles k p _ hrow rfl
  rw [List.erase_cons_head] at kids
  dsimp only
  rw [← next_eq k i j]
  exact kids

open private carbon_Z from TetraStereo.Examples.CumuleneRingPendant
open private arm_bounds from TetraStereo.Examples.CumuleneRingReturn
private theorem source_rows (k d : Nat) (p : CanonicalBranchNode) :
    RingAlkeneAuxiliary.source (unfoldRows k d p) = p := by cases d <;> simp [unfoldRows,RingAlkeneAuxiliary.source]

private theorem prefix_step (k i j d : Nat) (arm : i<2) (idx : j ≤ k+2) (tip : CanonicalSourceTree) (route : List Nat)
    (next : Corridor k tip route (unfoldRows k d (nextNode k i j))) :
    Corridor k tip ((nextNode k i j).atom::route) (unfoldRows k (d+1) (prefixNode k i j)) := by
  let p := prefixNode k i j
  have ⟨lo,hi⟩ := arm_bounds k i j arm idx
  have within : p.atom < carbonCount k := by change start k i+j < _; simp [carbonCount]; omega
  have nextC : (nextNode k i j).atom < carbonCount k := by
    have low : shared k < start k i := by simp [start,shared,TetraStereo.Examples.CumuleneRingFamily.donor]; omega
    simp only [nextNode]; split <;> simp [prefixNode,donorNode,carbonCount] <;> omega
  have hz : ∀ e, (nextNode k i j).atom < firstH k p.atom+e := by intro e; simp [firstH]; omega
  rw [unfoldRows,children_prefix k i j arm idx]
  simp only [List.map_cons,List.map_nil]
  nth_rw 1 [← source_rows k d (nextNode k i j)]
  apply Corridor.step _ _ _ _ _ _ next
  · exact carbon_Z _ _ within
  · rw [source_rows]; unfold nextNode; split <;> rfl
  · rw [source_rows,source_rows]; exact (Nat.ne_of_gt (hz 0))
  · rw [source_rows,source_rows]; exact (Nat.ne_of_gt (hz 1))
  · exact hydrogen_leaf k d p 0 lo hi (by decide)
  · exact hydrogen_leaf k d p 1 lo hi (by decide)

private def restRoute (k i j n : Nat) := run (start k i+j+1) n ++ [shared k]

private theorem cons_run (a n : Nat) : run a (n+1) = a :: run (a+1) n := by
  simp [run,List.range_succ_eq_map,List.map_map,Function.comp_def,Nat.add_right_comm,Nat.add_assoc]

private theorem spine (k i j n d : Nat) (arm : i<2) (len : j+n=k+2) :
    Corridor k (unfoldRows k d (donorNode k i)) (restRoute k i j n)
      (unfoldRows k (d+n+1) (prefixNode k i j)) := by
  induction n generalizing j with
  | zero =>
    have h : j=k+2 := by omega
    simpa [nextNode,h,restRoute,run,donorNode] using
      prefix_step k i j d arm (by omega) _ [] (by rw [nextNode,if_pos h]; exact Corridor.stop)
  | succ n ih =>
    have no : j ≠ k+2 := by omega
    have next := ih (j+1) (by omega)
    have st := prefix_step k i j (d+n+1) arm (by omega) _ _ (by simpa only [nextNode,if_neg no] using next)
    simpa [restRoute,cons_run,nextNode,no,prefixNode,Nat.add_assoc] using st

private def otherAtom (k i : Nat) := start k (1-i)+(k+2)
private def otherRay (k i d : Nat) := unfoldRows k d (child (donorNode k i) (otherAtom k i))
private def pendantRay (k i d : Nat) := unfoldRows k d (child (donorNode k i) (start k 2))
private def donorH (k i d : Nat) := unfoldRows k d (child (donorNode k i) (carbonCount k+1))

private theorem donor_children (k i : Nat) (arm : i<2) :
    let p := donorNode k i
    successors k p = [child p (otherAtom k i),child p (start k 2),child p (carbonCount k+1)] := by
  dsimp only
  rw [singles k _ _ (donor_row k) rfl]
  have e (j : Nat) : start k (j+1)-1 = start k j+(k+2) := by simp [start,r,Nat.succ_mul]; omega
  rw [e 0,e 1]
  interval_cases i <;> simp [donorNode,otherAtom,beq_iff_eq,start,r]

private theorem donor_history (k i x : Nat) (arm : i<2) (hx : x ∈ (donorNode k i).history) :
    x < start k 2 ∧ x ≠ fork k := by
  simp [donorNode,path,run] at hx
  rcases hx with h | ⟨j,hj,rfl⟩ | rfl
  · simp [h,shared,TetraStereo.Examples.CumuleneRingFamily.donor,start,r,fork]; omega
  · interval_cases i <;> simp [start,r,fork] at * <;> omega
  · simp [start,fork]

private theorem donor_pendant (k i d : Nat) (arm : i<2) (room : (molecule k).atomCount+1 ≤ d+start k 2) :
    view k (pendantRay k i d) = Priority.pendant k := by
  let q := donorNode k i
  have fresh : start k 2 ∉ q.history := fun h => (Nat.lt_irrefl _) (donor_history k i _ arm h).1
  have ranked : rank k (start k 2) = start k 2 := by simp (disch := omega) [rank,start,fork,r,if_neg]
  apply pendant_valid k d (child q (start k 2)) (by rwa [ranked]) rfl rfl (by simp [child,fresh])
  intro x hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact le_rfl
  · have ⟨lo,ne⟩ := donor_history k i x arm old
    rw [ranked]; simp (disch := omega) [rank,ne,start,r,if_neg] at lo ⊢; omega

private theorem donor_outgoing (k i d : Nat) (arm : i<2) (room : k+2 < d) :
    view k (otherRay k i d) = Priority.stem (k+3) (Priority.c []) := by
  let a := start k (1-i)
  let p := donorNode k i
  have avoid (j : Nat) (hj : j ≤ k+2) : a+j ∉ p.history := by
    intro mem
    simp [p,donorNode,path,run] at mem
    dsimp [a] at mem
    rcases mem with mem | ⟨t,ht,eq⟩ | mem <;> interval_cases i <;> simp [start,r,shared,TetraStereo.Examples.CumuleneRingFamily.donor] at * <;> omega
  apply return_stem k (1-i) (k+2) d (child p (otherAtom k i)) (by omega) (by omega) room rfl
  · simp [child,p,donorNode]
  · have f : otherAtom k i ∉ p.history := avoid _ (by omega)
    simp [child,f]
  · simp [child,p,donorNode]
  · intro u hu
    change a+u ∉ (a+(k+2)) :: p.history
    simp [avoid u (by omega),show u ≠ k+2 by omega]

open private head_hydrogen z_head leaf_of_row from TetraStereo.Examples.CumuleneRingAxis
private theorem donor_hydrogen (k i d : Nat) : view k (donorH k i d) = Priority.h := by
  let p := child (donorNode k i) (carbonCount k+1)
  have hr := head_hydrogen k 1 (by decide)
  have leaf : unfoldRows k d p = .node p .nil := leaf_of_row _ _ _ hr
  change view k (unfoldRows k d p) = _
  rw [leaf]
  rw [show CanonicalSourceForest.nil = .ofList [] by rfl,view_node]
  simpa [p,child,Priority.h] using congrArg (fun n => RingEndocyclicCoreCut.Tree.node n []) (z_head k 1 (by decide))

/-- Interpret a whole labeled tree. Its algebra can see every child subtree
and its multiplicity, independently of written sibling order. -/
def foldShape {α : Type} (f : Nat → Multiset α → α) : Priority.Tree → α
  | .node z xs => f z ((xs.map (foldShape f)) : List α)

def SameShape (x y : Priority.Tree) : Prop := ∀ {α : Type} (f : Nat → Multiset α → α), foldShape f x = foldShape f y

private theorem SameShape.wrap {x y} (h : SameShape x y) (n : Nat) :
    SameShape (Priority.stem n x) (Priority.stem n y) := by
  induction n with
  | zero => exact h
  | succ n ih => intro α f; simp [Priority.stem,Priority.meth,Priority.c,foldShape,ih f]

mutual
  private theorem realFirst_agrees {α : Type} (k : Nat) (f : Nat → Multiset α → α)
      (t : CanonicalSourceTree) : foldShape f (view k t) = foldShape f (realFirst (molecule k) t) := by
    cases t with
    | node p cs =>
      simp only [view,RingAlkeneAuxiliary.forwardTree,atomicTree,realFirst,foldShape,List.map_append,List.map_map]
      apply congrArg (f _)
      exact Quot.sound (forest_agrees k f cs)
  private theorem forest_agrees {α : Type} (k : Nat) (f : Nat → Multiset α → α)
      (cs : CanonicalSourceForest) :
      ((RingAlkeneAuxiliary.forwardForest cs).map (foldShape f ∘ atomicTree (molecule k))).Perm
        (((byKind (molecule k) false cs).map (foldShape f)) ++ ((byKind (molecule k) true cs).map (foldShape f))) := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      obtain ⟨p,cs⟩ := t
      have eq := realFirst_agrees k f (.node p cs)
      have tail := forest_agrees k f ts
      simp only [view] at eq
      cases h : p.forcedLeaf
      · simpa [RingAlkeneAuxiliary.forwardForest,byKind,h,eq] using List.Perm.cons (foldShape f (realFirst (molecule k) (.node p cs))) tail
      · simpa [RingAlkeneAuxiliary.forwardForest,byKind,h,eq] using
          (List.Perm.cons (foldShape f (realFirst (molecule k) (.node p cs))) tail).trans List.perm_middle.symm
end

private theorem side_shape (k i d : Nat) (arm : i<2) (enough : k+2 < d)
    (room : (molecule k).atomCount+1 ≤ d+start k 2) :
    view k (unfoldRows k (d+1) (donorNode k i)) =
      Priority.c [Priority.stem (k+3) (Priority.c []),Priority.pendant k,Priority.h] := by
  rw [unfoldRows,donor_children k i arm]; simp only [List.map_cons,List.map_nil,view_node]
  change RingEndocyclicCoreCut.Tree.node _ [view k (otherRay k i d),view k (pendantRay k i d),view k (donorH k i d)] = _
  rw [donor_outgoing _ _ _ arm enough,donor_pendant _ _ _ arm room,donor_hydrogen]
  have hc : shared k < carbonCount k := by simp [shared,TetraStereo.Examples.CumuleneRingFamily.donor,carbonCount,start,r]; omega
  simp [donorNode,Priority.c,carbon_Z _ _ hc]

private def armTree (k i d : Nat) := unfoldRows k d (prefixNode k i 0)

private theorem arm_shape (bs : List Bool) (i d : Nat) (arm : i<2) (enough : bs.length+2 < d)
    (room : (molecule bs.length).atomCount+1 ≤ d+start bs.length 2) :
    let k := bs.length
    SameShape (view k (armTree k i ((d+1)+(k+2)+1))) (Priority.stem (k+3) (Priority.walk bs 2 Priority.Junction.donor [Priority.Junction.term])) := by
  let k := bs.length
  have corr := spine k i 0 (k+2) (d+1) arm (by omega)
  have size : (restRoute k i 0 (k+2)).length = k+3 := by simp [restRoute,run]
  change SameShape (view k (unfoldRows _ _ _)) _
  rw [corr.forward,size,side_shape k i d arm enough room]
  apply SameShape.wrap
  intro α f
  change foldShape f (Priority.c [_,_,_]) = foldShape f (Priority.c [Priority.pendant k,Priority.stem (k+3) (Priority.c []),Priority.h])
  simp only [Priority.c,foldShape,List.map_cons,List.map_nil]
  apply congrArg (f 6)
  exact Quot.sound (List.Perm.swap _ _ _)

open private core physicalOnce readAxis formula root_step axial piCopy extend root_of_rows unfold_pi
  inside_edge outside_edge physical_retention from TetraStereo.Examples.CumuleneRingAxis
open private Priority.axis from TetraStereo.Examples.CumuleneRingFamily

private def axisRay (k d : Nat) (s : RingCoreCopies.Edges) :=
  RingCoreCopies.project (core k) (physicalOnce k s) (unfoldRows k d (axial 1))

private theorem axis_shape (k d : Nat) (s : RingCoreCopies.Edges) (sub : s.Sublist (interior k)) (room : k+3 ≤ d) :
    SameShape (view k (axisRay k d s)) (Priority.axis false ((interior k).map (fun e => !s.contains e))) := by
  have symm (a b) : physicalOnce k s a b = physicalOnce k s b a := by
    unfold physicalOnce RingCoreCopies.joins; congr 1; funext e; simp [Bool.or_comm]
  have first : physicalOnce k s 0 1 = true := by simp [physicalOnce,RingCoreCopies.joins]
  have last : physicalOnce k s (far k) (far k-1) = true :=
    List.any_eq_true.mpr ⟨(k+1,k+2),by simp,by simp [far]⟩
  have eq := formula k k 1 d _ symm last (by omega) (by simp [far]; omega) room
  rw [physical_retention k s sub] at eq
  simp only [show 1-1=0 by decide,symm 1 0,first,Bool.not_true] at eq
  intro α f
  exact (realFirst_agrees k f _).trans (congrArg (foldShape f) eq)

private def rootTable (k d : Nat) (s : RingCoreCopies.Edges) : CanonicalSourceTree :=
  .node (canonicalCenterRoot 0) (.ofList [axisRay k d s,armTree k 0 d,armTree k 1 d])

private theorem projected_root (k d : Nat) (s : RingCoreCopies.Edges) :
    RingCoreCopies.project (core k) (physicalOnce k s) (unfoldRows k (d+1) (canonicalCenterRoot 0)) =
      rootTable k d s := by
  have armEq (i : Nat) : extend (axial 0) (start k i) = prefixNode k i 0 := by
    simp [extend,axial,prefixNode,run,List.range_succ]
  obtain ⟨ax,ha⟩ := root_of_rows k d (axial 1)
  obtain ⟨c₀,h₀⟩ := root_of_rows k d (prefixNode k 0 0)
  obtain ⟨c₁,h₁⟩ := root_of_rows k d (prefixNode k 1 0)
  have inAxis := inside_edge k 0 (by simp [far])
  have out (i : Nat) := outside_edge k 0 (start k i) (by simp [start,far]; omega)
  have first : physicalOnce k s 0 1 = true := by simp [physicalOnce,RingCoreCopies.joins]
  rw [unfoldRows,root_step]
  simp only [rootTable,armTree,axisRay,armEq,List.map_cons,List.map_nil,unfold_pi,ha,h₀,h₁,
    CanonicalSourceForest.ofList,RingCoreCopies.project]
  simp [RingCoreCopies.projectForest,prefixNode,axial,piCopy,canonicalCenterRoot,inAxis,out,first]

private def cutRoot (k i d : Nat) (s : RingCoreCopies.Edges) : CanonicalSourceTree :=
  .node (canonicalCenterRoot 0) (.ofList [axisRay k d s,armTree k (1-i) d])

private theorem enter_arm (k i d : Nat) (s : RingCoreCopies.Edges) (route : List Nat) (arm : i<2) :
    RingAlkeneAuxiliary.incidentAt? (start k i :: route) none (rootTable k d s) =
      RingAlkeneAuxiliary.incidentAt? route (some (cutRoot k i d s)) (armTree k i d) := by
  have ax : RingAlkeneAuxiliary.source (axisRay k d s) = axial 1 := by
    obtain ⟨cs,h⟩ := root_of_rows k d (axial 1); simp [axisRay,h,RingCoreCopies.project,RingAlkeneAuxiliary.source]
  have src (j : Nat) : RingAlkeneAuxiliary.source (armTree k j d) = prefixNode k j 0 := source_rows _ _ _
  have axDiff (j : Nat) : axisRay k d s ≠ armTree k j d := by
    intro same
    have eq := congrArg (fun x => (RingAlkeneAuxiliary.source x).atom) same
    simp [ax,src,axial,prefixNode,start] at eq; omega
  have diff : armTree k 0 d ≠ armTree k 1 d := by
    intro same
    have eq := congrArg (fun x => (RingAlkeneAuxiliary.source x).atom) same
    simp [src,prefixNode,start,r] at eq
  have body (j : Nat) (rest : List Nat) (p : CanonicalSourceTree) (back : CanonicalSourceTree)
      (sel : (RingAlkeneAuxiliary.children (rootTable k d s)).filter (fun c => !(RingAlkeneAuxiliary.source c).forcedLeaf &&
          (RingAlkeneAuxiliary.source c).atom == start k j) = [p])
      (cut : RingAlkeneAuxiliary.cut (rootTable k d s) p none = back) :
      RingAlkeneAuxiliary.incidentAt? (start k j::rest) none (rootTable k d s) =
        RingAlkeneAuxiliary.incidentAt? rest (some back) p := by simp [RingAlkeneAuxiliary.incidentAt?,sel,cut]
  interval_cases i <;> apply body
  all_goals first
    | solve | simp (disch := omega) [List.filter_cons,if_neg,rootTable,RingAlkeneAuxiliary.children,src,ax,prefixNode,axial,CanonicalBranchNode.forcedLeaf,
        start,r,beq_iff_eq]
    | solve | simp [RingAlkeneAuxiliary.cut,rootTable,cutRoot,RingAlkeneAuxiliary.children,RingAlkeneAuxiliary.source,
        axDiff,diff,beq_iff_eq]

private theorem cut_shape (bs : List Bool) (i d : Nat) (s : RingCoreCopies.Edges) (arm : i<2)
    (mask : bs = (interior bs.length).map (fun e => !s.contains e)) (sub : s.Sublist (interior bs.length))
    (enough : bs.length+2 < d) (room : (molecule bs.length).atomCount+1 ≤ d+start bs.length 2) :
    let k := bs.length
    SameShape (view k (cutRoot k i ((d+1)+(k+2)+1) s))
      (Priority.sortedFork bs (Priority.stem (k+3) (Priority.walk bs 2 Priority.Junction.donor [Priority.Junction.term]))) := by
  let k := bs.length
  change SameShape (view k (.node (canonicalCenterRoot 0) (.ofList [_,_]))) _
  rw [view_node]
  intro α f
  have a := axis_shape k ((d+1)+(k+2)+1) s sub (by omega) f
  have b := arm_shape bs (1-i) d (by omega) enough room f
  have za : (molecule k).atomZAt (canonicalCenterRoot 0).atom = 6 :=
    carbon_Z k 0 (by simp [carbonCount,start])
  have a' : foldShape f (view k (axisRay k ((d+1)+(k+2)+1) s)) = foldShape f (Priority.axis false bs) := by
    exact a.trans (congrArg (fun bits => foldShape f (Priority.axis false bits)) mask.symm)
  simp only [Priority.sortedFork]
  split <;> simp only [Priority.c,foldShape,List.map_cons,List.map_nil,za,a',b,k]
  apply congrArg (f 6); exact Quot.sound (List.Perm.swap _ _ _)

/-- General molecular occurrence enumeration, physical core projection and
the production zipper at one of the two donor occurrences. -/
def rawDonorTrees? (k i : Nat) (s : RingCoreCopies.Edges) : Option (List CanonicalSourceTree) := do
  let root ← RingCoreCopies.occurrenceTree? (molecule k) ((molecule k).atomCount+2) (canonicalCenterRoot 0)
  RingAlkeneAuxiliary.incidentAt? (path k i ++ [shared k]) none
    (RingCoreCopies.project (core k) (physicalOnce k s) root)

private theorem incoming_source (trail : List Nat) (last : Nat) (t : CanonicalSourceTree) (prev : Option CanonicalSourceTree)
    {back : CanonicalSourceTree} {rest : List CanonicalSourceTree}
    (read : RingAlkeneAuxiliary.incidentAt? (trail++[last]) prev t = some (back::rest)) :
    (RingAlkeneAuxiliary.source back).atom = trail.getLastD (RingAlkeneAuxiliary.source t).atom := by
  induction trail generalizing t prev with
  | nil =>
    simp only [List.nil_append,RingAlkeneAuxiliary.incidentAt?] at read
    split at read
    · cases read
      rfl
    · contradiction
  | cons a trail ih =>
    simp only [List.cons_append,RingAlkeneAuxiliary.incidentAt?] at read
    split at read
    · rename_i x chosen
      have hx : x ∈ (RingAlkeneAuxiliary.children t).filter
          (fun c => !(RingAlkeneAuxiliary.source c).forcedLeaf && (RingAlkeneAuxiliary.source c).atom == a) := by
        rw [chosen]; simp
      have atom := (List.mem_filter.mp hx).2
      simp only [Bool.and_eq_true,beq_iff_eq] at atom
      simpa only [List.getLastD_cons,atom.2] using ih x _ read
    · contradiction

private theorem all_rays (bs : List Bool) (i : Nat) (s : RingCoreCopies.Edges) (arm : i<2)
    (mask : bs = (interior bs.length).map (fun e => !s.contains e)) (sub : s.Sublist (interior bs.length)) :
    let k := bs.length
    ∃ back out side hydrogen, rawDonorTrees? k i s = some [back,out,side,hydrogen] ∧
      SameShape (view k back) (Priority.donorRays bs).incoming ∧
      view k out = (Priority.donorRays bs).outgoing ∧ view k side = (Priority.donorRays bs).pendant ∧
      view k hydrogen = Priority.h ∧
      [back,out,side,hydrogen].map (fun t => (RingAlkeneAuxiliary.source t).atom) =
        [start k i+(k+2),otherAtom k i,start k 2,carbonCount k+1] := by
  let k := bs.length
  let d := 13*k+52
  let fuel := d+1+(k+2)+1
  have count : (molecule k).atomCount+2 = fuel+1 := by rw [atom_count]; dsimp [fuel,d]; omega
  have ok : k+2 < d := by dsimp [d]; omega
  have room : (molecule k).atomCount+1 ≤ d+start k 2 := by rw [atom_count]; simp [start,r,d]; omega
  have corr := spine k i 0 (k+2) (d+1) arm (by omega)
  obtain ⟨back,read,bshape⟩ := corr.backward (cutRoot k i fuel s)
  have pathEq : path k i ++ [shared k] = start k i :: restRoute k i 0 (k+2) := by
    unfold path restRoute r; rw [cons_run]; rfl
  have donorSides : RingAlkeneAuxiliary.children (unfoldRows k (d+1) (donorNode k i)) =
      [otherRay k i d,pendantRay k i d,donorH k i d] := by
    rw [unfoldRows,donor_children k i arm]; simp [RingAlkeneAuxiliary.children,otherRay,pendantRay,donorH]
  change ∃ back out side hydrogen, rawDonorTrees? k i s = some [back,out,side,hydrogen] ∧ _
  have raw : rawDonorTrees? k i s = some [back,otherRay k i d,pendantRay k i d,donorH k i d] := by
    unfold rawDonorTrees?
    rw [raw_tree_eq_unfoldRows _ _ (by rw [atom_count]; omega),count]
    change RingAlkeneAuxiliary.incidentAt? _ none (RingCoreCopies.project _ _ (unfoldRows k (fuel+1) _)) = _
    rw [projected_root,pathEq,enter_arm k i fuel s _ arm]
    simpa only [donorSides] using read
  refine ⟨back,otherRay k i d,pendantRay k i d,donorH k i d,raw,?_,?_,?_,donor_hydrogen k i d,?_⟩
  · have size : (restRoute k i 0 (k+2)).length = k+3 := by simp [restRoute,run]
    rw [bshape,size]
    change SameShape _ (Priority.move (k+3) _)
    rw [Priority.move_eq_stem]
    apply SameShape.wrap
    exact @cut_shape bs i d s arm mask sub ok room
  · exact donor_outgoing k i d arm ok
  · exact donor_pendant k i d arm room

  · unfold rawDonorTrees? at raw
    rw [raw_tree_eq_unfoldRows _ _ (by rw [atom_count]; omega)] at raw
    have parent := incoming_source (path k i) (shared k) _ none raw
    have last (v : Nat) : (path k i).getLastD v = start k i+(k+2) := by
      simp [path,r,run,List.range_succ]
    simp only [last] at parent
    simp [parent,otherRay,pendantRay,donorH,source_rows,child,k]

/-- The actual input to the donor sort carries each physical atom together
with its ray shape, including the incoming atom reconstructed by the zipper. -/
theorem labelled_raw_donor_trees (k i : Nat) (s : RingCoreCopies.Edges) (arm : i<2) (sub : s.Sublist (interior k)) :
    let bs := (interior k).map (fun e => !s.contains e)
    ∃ back out side hydrogen, rawDonorTrees? k i s = some [back,out,side,hydrogen] ∧
      SameShape (view k back) (Priority.donorRays bs).incoming ∧
      view k out = (Priority.donorRays bs).outgoing ∧ view k side = (Priority.donorRays bs).pendant ∧
      view k hydrogen = Priority.h ∧
      [back,out,side,hydrogen].map (fun t => (RingAlkeneAuxiliary.source t).atom) =
        [start k i+(k+2),otherAtom k i,start k 2,carbonCount k+1] := by
  let bs := (interior k).map (fun e => !s.contains e)
  have len : bs.length = k := by simp [bs,(physical_switches k).1]
  simpa only [len] using all_rays bs i s arm (by rw [len]) (by rwa [len])

/-- For every order, every sublist of suppressed physical interior bonds and
either path to the donor, the general reader succeeds. Its four complete
incident rays have the prescribed symbolic shapes. Sibling ordering is
immaterial on the reoriented incoming ray. The three other equalities even
preserve the order in the raw bond table. -/
theorem general_raw_donor_trees (k i : Nat) (s : RingCoreCopies.Edges) (arm : i<2) (sub : s.Sublist (interior k)) :
    let bs := (interior k).map (fun e => !s.contains e)
    ∃ back out side hydrogen, rawDonorTrees? k i s = some [back,out,side,hydrogen] ∧
      SameShape (atomicTree (molecule k) (RingAlkeneAuxiliary.forwardTree back)) (Priority.donorRays bs).incoming ∧
      atomicTree (molecule k) (RingAlkeneAuxiliary.forwardTree out) = (Priority.donorRays bs).outgoing ∧
      atomicTree (molecule k) (RingAlkeneAuxiliary.forwardTree side) = (Priority.donorRays bs).pendant ∧
      atomicTree (molecule k) (RingAlkeneAuxiliary.forwardTree hydrogen) = .node 1 [] := by
  obtain ⟨a,b,c,h,read,sa,sb,sc,sh,_⟩ := labelled_raw_donor_trees k i s arm sub
  exact ⟨a,b,c,h,read,sa,sb,sc,sh⟩

end TetraStereo.Examples.CumuleneRingFamily.RawTrees

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.general_raw_donor_trees
