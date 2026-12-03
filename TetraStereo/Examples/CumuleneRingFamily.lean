import TetraStereo.Engine.RingAlkeneAuxiliary

/-! A cycle of two equal methylene paths from the cumulene terminus to a single
shared donor. A third path from that donor reaches the competing trivalent C+. -/
namespace TetraStereo.Examples.CumuleneRingFamily
open TetraStereo.OneCenter TetraStereo.Engine
open BlueBookP91 (Descriptor)

-- Number the axis outwards from the ring terminus 0. Each range below contains
-- fresh vertices. The two ring paths share precisely their endpoints 0 and D.
private def run (first n : Nat) := (List.range n).map (first + ·)
private def r (k : Nat) := k+3
def far (k : Nat) := k+2
private def donor (k : Nat) := k+4
private def fork (k : Nat) := k+5
private def start (k i : Nat) := k+6 + i*r k
private def path (k i : Nat) := run (start k i) (r k)
private def edges (vs : List Nat) := vs.zip vs.tail
private def bonds (kind : ParsedBondKind) (vs : List Nat) : List RawBond :=
  (edges vs).map fun (i,j) => ⟨i,j,kind⟩

private def carbonCount (k : Nat) := start k 4 + k + 2

-- Every CH₂ has two hydrogen neighbours. The extra hydrogen on the last atom
-- of alkyl branch 3 makes it CH₃. The final two atoms of branch 4 form ethyl.
private def hydrogenParents (k : Nat) :=
  let b := start k 4 + k
  [far k, donor k] ++ List.replicate 3 (far k+1) ++
    (run (start k 0) (4*r k)).flatMap (fun v => [v,v]) ++ [start k 4 - 1] ++
    [b,b,b+1,b+1,b+1]

private def carbonSpec (k i : Nat) :=
  let c := AtomSpec.aliphatic .C
  if i == fork k then {c with charge := 1, explicitHydrogens? := some 0}
  else if start k 4 ≤ i && i < start k 4+k then {c with explicitHydrogens? := some 0} else c

private def carbonBonds (k : Nat) :=
  let arms := [0,1].flatMap fun i => bonds .single ([0] ++ path k i ++ [donor k])
  let side := bonds .single ([fork k] ++ run (start k 4) (k+2))
  bonds .double (run 0 (k+3)) ++ (arms ++ bonds .single ([donor k] ++ path k 2 ++ [fork k]) ++
    bonds .single ([fork k] ++ path k 3) ++ side ++ bonds .single [far k,far k+1])

def molecule (k : Nat) : RawMolecule := Id.run do
  let carbons := (List.range (carbonCount k)).map (carbonSpec k)
  let hydrogens := hydrogenParents k
  let hydrogenBonds := hydrogens.zipIdx.map fun (parent,i) => (⟨parent,carbonCount k+i,.single⟩ : RawBond)
  return {
    atoms := carbons ++ List.replicate hydrogens.length (.aliphatic .H)
    bonds := carbonBonds k ++ hydrogenBonds}

/-- Exchange the two equal blocks of ring carbons, fixing all other nuclei in
the carbon skeleton. Explicit hydrogen incidence is recorded by the multiset
of parents, since every hydrogen has one single bond and identical atom data. -/
private def swapArm (k v : Nat) :=
  if start k 0 ≤ v && v < start k 1 then v + r k
  else if start k 1 ≤ v && v < start k 2 then v - r k else v

private theorem swap_fixed (k v : Nat) (out : v < start k 0 ∨ start k 2 ≤ v) : swapArm k v = v := by
  simp [swapArm,start] at *
  split <;> (try split) <;> omega

private theorem swap_paths (k : Nat) :
    (path k 0).map (swapArm k) = path k 1 ∧ (path k 1).map (swapArm k) = path k 0 := by
  constructor <;> simp only [path,run,List.map_map] <;> apply List.map_congr_left <;>
    intro i hi <;> have lt := List.mem_range.mp hi <;>
    simp [Function.comp_apply,swapArm,start] <;> split <;> omega

private theorem fixed_run (k a n : Nat) (out : a+n ≤ start k 0 ∨ start k 2 ≤ a) :
    (run a n).map (swapArm k) = run a n := by
  conv_rhs => rw [← List.map_id (run a n)]
  apply List.map_congr_left
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  apply swap_fixed
  have := List.mem_range.mp hi
  omega

private def relabelBond (f : Nat → Nat) (e : RawBond) : RawBond := ⟨f e.source,f e.target,e.kind⟩
private theorem map_bonds (f : Nat → Nat) (kind : ParsedBondKind) (vs : List Nat) :
    (bonds kind vs).map (relabelBond f) = bonds kind (vs.map f) := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    cases vs with
    | nil => rfl
    | cons b vs => exact congrArg (_ :: ·) ih

private theorem run_add (a m n : Nat) : run a (m+n) = run a m ++ run (a+m) n := by
  simp [run,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]

/-- An atom renumbering that exchanges the two ring arms preserves the entire
labelled carbon bond table up to record order, all carbon specifications, and
the multiset of parents of all explicit hydrogens. -/
theorem ring_exchange (k : Nat) :
    (∀ v, swapArm k (swapArm k v) = v ∧ carbonSpec k (swapArm k v) = carbonSpec k v) ∧
    ((carbonBonds k).map (relabelBond (swapArm k))).Perm (carbonBonds k) ∧
    ((hydrogenParents k).map (swapArm k)).Perm (hydrogenParents k) := by
  have small {v : Nat} (h : v < start k 0) := swap_fixed k v (Or.inl h)
  have large {v : Nat} (h : start k 2 ≤ v) := swap_fixed k v (Or.inr h)
  have fix0 := small (v := 0) (by simp [start])
  have fixD := small (v := donor k) (by simp [start,donor])
  have fixQ := small (v := fork k) (by simp [start,fork])
  have fixF := small (v := far k) (by simp [start,far])
  have fixM := small (v := far k+1) (by simp [start,far])
  have fixP (i : Nat) (hi : 2 ≤ i) : (path k i).map (swapArm k) = path k i := by
    apply fixed_run
    right; unfold start; gcongr
  obtain ⟨ex0,ex1⟩ := swap_paths k
  have ordinary {v : Nat} (lo : start k 0 ≤ v) (hi : v < start k 2) :
      carbonSpec k v = .aliphatic .C := by
    have nq : v ≠ fork k := by simp [start,fork] at *; omega
    have low : ¬start k 4 ≤ v := by simp [start] at *; omega
    simp [carbonSpec,nq,low]
  refine ⟨?_,?_,?_⟩
  · intro v
    by_cases left : start k 0 ≤ v ∧ v < start k 1
    · have pos : swapArm k v = v+r k := by simp [swapArm,left]
      have next : start k 1 ≤ v+r k ∧ v+r k < start k 2 := by simp [start] at *; omega
      simp only [pos]
      constructor
      · simp [swapArm,start] at *; split <;> omega
      · rw [ordinary (v := v+r k) (by simp [start] at *; omega) next.2,
          ordinary left.1 (by simp [start] at *; omega)]
    · by_cases right : start k 1 ≤ v ∧ v < start k 2
      · have pos : swapArm k v = v-r k := by simp [swapArm,left,right]
        have prev : start k 0 ≤ v-r k ∧ v-r k < start k 1 := by simp [start] at *; omega
        rw [pos]
        constructor
        · simp [swapArm,prev]; simp [start] at right; omega
        · rw [ordinary prev.1 (by simp [start] at *; omega),
            ordinary (v := v) (by simp [start] at *; omega) right.2]
      · have fixed : swapArm k v = v := by simp [swapArm,left,right]
        rw [fixed,fixed]; exact ⟨rfl,rfl⟩
  · have core := fixed_run k 0 (k+3) (Or.inl (by simp [start]))
    have side := fixed_run k (start k 4) (k+2) (Or.inr (by simp [start]; omega))
    simp only [carbonBonds,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,map_bonds,List.map_cons,List.map_nil,fix0,fixD,fixQ,
      fixF,fixM,ex0,ex1,core,side,fixP 2 (by decide),fixP 3 (by decide)]
    exact (((List.perm_append_comm.append_right _).append_right _).append_right _ |>.append_right _).append_left _
  · have splitRun : run (start k 0) (4*r k) = path k 0 ++ path k 1 ++ path k 2 ++ path k 3 := by
      unfold path
      rw [show 4*r k = ((r k + r k) + r k) + r k by omega,run_add,run_add,run_add]
      simp only [start,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.succ_mul,Nat.add_assoc]
    have exchange : ((run (start k 0) (4*r k)).map (swapArm k)).Perm (run (start k 0) (4*r k)) := by
      rw [splitRun]
      simp only [List.map_append,ex0,ex1,fixP 2 (by decide),fixP 3 (by decide)]
      exact (List.perm_append_comm.append_right _).append_right _
    have twice : (((run (start k 0) (4*r k)).flatMap (fun v => [v,v])).map (swapArm k)).Perm
        ((run (start k 0) (4*r k)).flatMap (fun v => [v,v])) := by
      simpa [List.flatMap_map,List.map_flatMap,Function.comp_def] using exchange.flatMap_right (fun v => [v,v])
    have last := large (v := start k 4-1) (by simp [start,r]; omega)
    have end0 := large (v := start k 4+k) (by simp [start]; omega)
    have end1 := large (v := start k 4+k+1) (by simp [start]; omega)
    simp only [hydrogenParents,List.map_append,List.map_cons,List.map_nil,List.map_replicate,fixF,fixD,fixM,last,end0,end1]
    exact ((twice.append_left _).append_right _).append_right _

/-- Local roles 0–3 are the two ring neighbours of D, its tether, and its
hydrogen. Roles 4–9 are the two axis terminals and their four exterior rays.
All are distinct for this subdivision. -/
private def referencePoint (planar : Bool) : Nat → CartesianPoint3
  | 0 => ⟨4,0,-14⟩ | 1 => ⟨-4,0,-14⟩ | 2 => ⟨0,4,-22⟩ | 3 => ⟨0,-4,-22⟩
  | 4 => ⟨0,0,0⟩ | 5 => ⟨0,0,12⟩ | 6 => ⟨4,0,-2⟩ | 7 => ⟨-4,0,-2⟩
  | 8 => if planar then ⟨4,0,14⟩ else ⟨0,4,14⟩
  | _ => if planar then ⟨-4,0,14⟩ else ⟨0,-4,14⟩

private def referenceIds (k : Nat) :=
  [start k 1-1,start k 2-1,start k 2,carbonCount k+1,0,far k,start k 0,start k 1,far k+1,carbonCount k]

/-- Rational coordinates give the same ten local reference positions at every
order. Subdivision interpolates points on the two sides of the ring and axis. -/
def geometry (k : Nat) (m : RawMolecule) : SpatialConfiguration := Id.run do
  let n : ℚ := r k
  let carbon := fun (v : Nat) =>
    let point := fun (x y z : ℚ) => (⟨x,y,z⟩ : CartesianPoint3)
    if v ≤ far k then point 0 0 (12*v/(far k : ℚ))
    else if v == far k+1 then referencePoint (k%2 == 1) 8
    else if v == donor k then point 0 0 (-18)
    else if v == fork k then point 0 (4*n+4) (-22)
    else if v < start k 2 then
      let left := v < start k 1
      let offset := v - start k (if left then 0 else 1)
      point (if left then 4 else -4) 0 (-2-12*offset/(n-1))
    else if v < start k 3 then point 0 (4*((v-start k 2 : Nat) : ℚ)+4) (-22)
    else if v < start k 4 then point (4*((v-start k 3 : Nat) : ℚ)+4) (4*n+6) (-22)
    else point (-4*((v-start k 4 : Nat) : ℚ)-4) (4*n+6) (-22)
  let ids := referenceIds k
  let positions := (List.range m.atomCount).map fun v =>
    let i := ids.idxOf v
    if i < ids.length then referencePoint (k%2 == 1) i else
    if v < carbonCount k then carbon v else
    let u := (m.writtenNeighbors v).head!
    let h := ((m.writtenNeighbors u).filter (fun i => m.atomZAt i == 1)).idxOf v
    let atC := carbon u
    ⟨atC.x + (if h == 0 then 1 else -1), atC.y + (if h == 1 then 2 else -2),
     atC.z + (if h == 2 then 1 else -1)⟩
  return ⟨positions⟩

/-- The two simple paths have disjoint interiors and distinct shared endpoints.
Every listed arc is an actual single bond in the generated raw table. -/
theorem ring_subdivision (k : Nat) :
    0 ≠ donor k ∧ (path k 0).Disjoint (path k 1) ∧
    ∀ i ∈ [0,1], ((0 :: path k i) ++ [donor k]).Nodup ∧
      (path k i).length = k+3 ∧
      ∀ e ∈ bonds .single ((0 :: path k i) ++ [donor k]), e ∈ (molecule k).bonds := by
  have bounds (i x : Nat) (hx : x ∈ path k i) : start k i ≤ x ∧ x < start k i + r k := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have lt := List.mem_range.mp hj
    omega
  refine ⟨by simp [donor], ?_, ?_⟩
  · apply List.disjoint_left.mpr
    intro x a b
    have ha := (bounds _ _ a).2
    have hb := (bounds _ _ b).1
    simp [start] at ha hb
    omega
  · intro i hi
    have low : donor k < start k i := by unfold donor start; omega
    have nd : (path k i).Nodup := List.Nodup.map (f := (start k i + ·)) (fun _ _ h => Nat.add_left_cancel h) List.nodup_range
    have nod : donor k ∉ path k i := fun h => (Nat.not_le_of_gt low) (bounds _ _ h).1
    have noz : 0 ∉ path k i := by
      intro h
      have := (bounds _ _ h).1
      omega
    refine ⟨?_,by simp [path,run,r],?_⟩
    · simp [List.nodup_append,nd,noz,donor]
      intro x hx bad
      apply nod
      simpa [donor,← bad] using hx
    · intro e he
      have mem : e ∈ [0,1].flatMap (fun j => bonds .single ([0] ++ path k j ++ [donor k])) :=
        List.mem_flatMap.mpr ⟨i,hi,he⟩
      change e ∈ ((_ ++ (([0,1].flatMap _) ++ _ ++ _ ++ _ ++ _)) ++ _)
      simp only [List.mem_append] at *
      tauto

theorem atom_count (k : Nat) : (molecule k).atomCount = 14*k+55 := by
  simp [molecule,RawMolecule.atomCount,hydrogenParents,carbonCount,start,r,run,List.length_flatMap,Function.comp_def,List.map_const']
  omega

/-- The atom table supplies carbon throughout the skeleton and hydrogen
throughout the explicit hydrogen suffix. -/
theorem physical_element (k i : Nat) (hi : i < (molecule k).atomCount) :
    (molecule k).atomZAt i = if i < carbonCount k then 6 else 1 := by
  have count : (molecule k).atomCount = carbonCount k + (hydrogenParents k).length := by
    simp [molecule,RawMolecule.atomCount]
  simp only [RawMolecule.atomZAt,RawMolecule.atomAt?,RingHydrogenCompletion.listGet?_eq_getElem?]
  let cs := (List.range (carbonCount k)).map (carbonSpec k)
  have len : cs.length = carbonCount k := by simp [cs]
  have atoms : (molecule k).atoms = cs ++ List.replicate (hydrogenParents k).length (.aliphatic .H) := rfl
  rw [atoms]
  by_cases hc : i < carbonCount k
  · rw [List.getElem?_append_left (by omega : i < cs.length), if_pos hc]
    simp only [cs,List.getElem?_map,List.getElem?_range hc,Option.map_some]
    change (carbonSpec k i).element.atomicNumber = 6
    unfold carbonSpec
    split <;> (try split) <;> rfl
  · have after : i - cs.length < (hydrogenParents k).length := by omega
    rw [List.getElem?_append_right (by omega : cs.length ≤ i),if_neg hc]
    simp [after]
    rfl

private theorem far_elements (k : Nat) :
    ((molecule k).atomZAt (far k+1), (molecule k).atomZAt (carbonCount k)) = (6,1) := by
  have hi : far k+1 < carbonCount k := by simp [far,carbonCount,start,r]; omega
  have bound : carbonCount k < (molecule k).atomCount := by rw [atom_count]; simp [carbonCount,start,r]; omega
  rw [physical_element _ _ (by omega),physical_element _ _ bound]
  simp [hi]

private def observed (k i : Nat) : Option CartesianPoint3 := do
  let v ← (referenceIds k)[i]?
  (geometry k (molecule k)).positions[v]?

/-- Observe the ten fixed roles through their actual atom IDs in the full
coordinate table. The ring-side and donor-side terminal frames are disjoint. -/
private theorem observed_eq (k : Nat) :
    observed k = fun i => if i < 10 then some (referencePoint (k%2 == 1) i) else none := by
  have nd : (referenceIds k).Nodup := by
    simp [referenceIds,start,r,carbonCount,far]
    omega
  funext i
  by_cases hi : i < (referenceIds k).length
  · let v := (referenceIds k)[i]
    have idx : (referenceIds k).idxOf v = i := nd.idxOf_getElem i hi
    have mem : v ∈ referenceIds k := List.getElem_mem hi
    have bound : v < (molecule k).atomCount := by
      rw [atom_count]
      simp [referenceIds,start,r,carbonCount,far] at mem
      omega
    have read : (List.range (molecule k).atomCount)[v]? = some v := by
      simp [List.length_range, bound]
    have ten : i < 10 := hi
    simp only [observed,List.getElem?_eq_getElem hi,ten,if_true]
    change ((List.range _).map _)[v]? = _
    simp [List.getElem?_map, read, idx, hi]
  · have ten : ¬i < 10 := hi
    simp [observed,List.getElem?_eq_none (Nat.le_of_not_gt hi),ten]

def expected (k : Nat) (allSuppressed : Bool) : Descriptor :=
  if k % 2 == 1 then (if allSuppressed then .seqCis else .seqTrans)
  else if allSuppressed then .lowercaseP else .lowercaseM

def axisVertices (k : Nat) := run 0 (k+3)
def interior (k : Nat) := edges (run 1 (k+1))

private theorem run_edges (a n : Nat) :
    edges (run a (n+1)) = (List.range n).map (fun j => (a+j,a+j+1)) := by
  apply List.ext_getElem
  · simp [edges,run]
  · intro i hi hj
    simp [edges,run,List.getElem_tail,Nat.add_assoc]

/-- Index i controls the physical double bond from i+1 to i+2, measured from
the ring terminus. The physical axis has one additional bond at either end. -/
theorem physical_switches (k : Nat) :
    interior k = (List.range k).map (fun i => (i+1,i+2)) ∧
    ∀ i : Fin k, (⟨i.val+1,i.val+2,.double⟩ : RawBond) ∈ (molecule k).bonds := by
  constructor
  · rw [interior,run_edges]
    apply List.map_congr_left
    intro i _
    congr 1 <;> omega
  · intro i
    have he : (i.val+1,i.val+2) ∈ edges (run 0 (k+3)) := by
      rw [run_edges 0 (k+2)]
      exact List.mem_map.mpr ⟨i.val+1,List.mem_range.mpr (by omega),by simp⟩
    have hb : (⟨i.val+1,i.val+2,.double⟩ : RawBond) ∈ bonds .double (run 0 (k+3)) :=
      List.mem_map.mpr ⟨_,he,rfl⟩
    change _ ∈ ((bonds .double (run 0 (k+3)) ++ _) ++ _)
    exact List.mem_append_left _ (List.mem_append_left _ hb)

namespace Priority
open TetraStereo.OneCenter.RawMolecule (CanonicalAtomicEntry compareSparseCanonicalLayer compareCIPAtomicLabel)
abbrev Tree := TetraStereo.Engine.RingEndocyclicCoreCut.Tree
private def c (xs : List Tree) : Tree := .node 6 xs
private def h : Tree := .node 1 []
private def meth (t : Tree) := c [t,h,h]
private def methyl := c [h,h,h]
private def stem : Nat → Tree → Tree
  | 0, t => t
  | n+1, t => meth (stem n t)

-- The path records senior sibling slots. Atom numbers never break a tie.
private def sphere : Nat → List Nat → Tree → List CanonicalAtomicEntry
  | 0, p, .node z _ => [(p,⟨z,1⟩)]
  | n+1, p, .node _ xs => xs.zipIdx.flatMap fun (x,i) => sphere n (p++[i]) x

private abbrev cmp := compareSparseCanonicalLayer compareCIPAtomicLabel
/-- The first unequal layer, at every enclosing sibling path. -/
def First (a b : Tree) (d : Nat) (o : Ordering) : Prop := ∀ p,
  (∀ i, i < d → sphere i p a = sphere i p b) ∧ cmp (sphere d p a) (sphere d p b) = o

private theorem entry_self (p : List Nat) (z : RawMolecule.CIPAtomicLabel) :
    RawMolecule.compareSparseCanonicalEntry compareCIPAtomicLabel (p,z) (p,z) = .eq := by
  simp [RawMolecule.compareSparseCanonicalEntry,RawMolecule.compareCanonicalPath,
    Ordering.byKey,compareLex,flip]

private theorem prefix_cancel (xs ys zs : List CanonicalAtomicEntry) :
    cmp (xs++ys) (xs++zs) = cmp ys zs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,z⟩ := x
    simpa [cmp,compareSparseCanonicalLayer,List.compareLex,entry_self] using ih

@[simp] private theorem leaf_deeper (d : Nat) (p : List Nat) (z : Nat) :
    sphere (d+1) p (.node z []) = [] := rfl

private theorem meth_step (a b : Tree) {d : Nat} (pos : 0 < d) (o : Ordering)
    (f : First a b d o) : First (meth a) (meth b) (d+1) o := by
  intro p
  constructor
  · intro i lt
    cases i with
    | zero => rfl
    | succ i =>
      have eq := (f (p++[0])).1 i (by omega)
      simpa [meth,c,sphere,List.zipIdx] using eq
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    simpa [meth,c,h,sphere,List.zipIdx] using (f (p++[0])).2

private theorem stem_step (n : Nat) (a b : Tree) {d : Nat} (pos : 0 < d) (o : Ordering)
    (f : First a b d o) : First (stem n a) (stem n b) (d+n) o := by
  induction n with
  | zero => exact f
  | succ n ih => exact meth_step _ _ (d := d+n) (by omega) _ ih

/-- Both directed duplicates of a retained interior edge. The far terminal
edge counts once, including when the walk reaches it with a back duplicate. -/
private def axis (back : Bool) : List Bool → Tree
  | [] => c ([c [methyl,h]] ++ (if back then [c []] else []))
  | b::bs => c ([axis b bs] ++ (if back then [c []] else []) ++ (if b then [c []] else []))
private def branch : Nat → Tree
  | 0 => meth methyl
  | n+1 => c [branch n]
private theorem axis_carbon (b : Bool) (bs : List Bool) : ∃ xs, axis b bs = c xs := by
  cases bs <;> exact ⟨_,rfl⟩
private theorem branch_carbon (n : Nat) : ∃ xs, branch n = c xs := by
  cases n <;> exact ⟨_,rfl⟩

private def depth : List Bool → Nat
  | [] | true :: _ => 1
  | false :: bs => depth bs + 1
private theorem depth_bounds (bs : List Bool) : 0 < depth bs ∧ depth bs ≤ bs.length+1 := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b with
    | false => simp [depth]; omega
    | true => simp [depth]

private def order (bs : List Bool) := if bs.contains true then Ordering.gt else .lt

private theorem single_step (a b : Tree) {d : Nat} (o : Ordering) (f : First a b d o) :
    First (c [a]) (c [b]) (d+1) o := by
  intro p
  constructor
  · intro i hi
    cases i with
    | zero => rfl
    | succ i => simpa [sphere,c,List.zipIdx] using (f (p++[0])).1 i (by omega)
  · simpa [sphere,c,List.zipIdx] using (f (p++[0])).2

private theorem axis_order (bs : List Bool) : First (axis false bs) (branch bs.length) (depth bs) (order bs) := by
  induction bs with
  | nil =>
    intro p
    constructor
    · intro i hi; have : i = 0 := by simpa [depth] using hi
      subst i; rfl
    · simp [depth,axis,branch,order,meth,methyl,h,c,sphere,List.zipIdx,cmp,
        compareSparseCanonicalLayer,List.compareLex,entry_self]
  | cons b bs ih =>
    cases b with
    | false => simpa [depth,order,axis,branch] using single_step _ _ _ ih
    | true =>
      intro p
      obtain ⟨xs,hx⟩ := axis_carbon true bs
      obtain ⟨ys,hy⟩ := branch_carbon bs.length
      constructor
      · intro i hi; have : i = 0 := by simpa [depth] using hi
        subst i; rfl
      · simp [depth,order,axis,branch,hx,hy,c,sphere,List.zipIdx,cmp,
          compareSparseCanonicalLayer,List.compareLex,entry_self]

private theorem same_stem (n : Nat) (a b : Tree) (i : Nat) (lt : i < n) (p : List Nat) :
    sphere i p (stem n a) = sphere i p (stem n b) := by
  induction n generalizing i p with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [stem,meth,c,sphere,List.zipIdx] using ih i (by omega) (p++[0])

private theorem fork_step (u v a b : Tree) {d : Nat} (o : Ordering) (f : First a b d o)
    (common : ∀ p i, i ≤ d → sphere i p u = sphere i p v) :
    First (c [u,a]) (c [v,b]) (d+1) o := by
  intro p
  constructor
  · intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      simp [c,sphere,List.zipIdx,common _ i (by omega : i ≤ d),(f (p++[1])).1 i (by omega)]
  · simp [c,sphere,List.zipIdx,common _ d (by omega),prefix_cancel,(f (p++[1])).2]

private theorem compare_entry (p : List Nat) (x y : Nat) :
    RawMolecule.compareSparseCanonicalEntry compareCIPAtomicLabel
      (p,⟨x,1⟩) (p,⟨y,1⟩) = compare x y := by
  have diagonal : List.compareLex compare p p = .eq := by
    induction p with
    | nil => rfl
    | cons x xs ih => simp [List.compareLex,ih]
  simp [diagonal,RawMolecule.compareSparseCanonicalEntry,RawMolecule.compareCanonicalPath,Ordering.byKey,
    compareLex,flip,compareCIPAtomicLabel,RawMolecule.CIPAtomicLabel.effectiveDenominator]

/-- Sorting the two carbon children of a real fork requires only their first
child layer. The methylene has C,H,H and the axis has C or C,C. -/
private theorem senior_child (bs : List Bool) (xs : List Tree) :
    First (axis false bs) (meth (c xs)) 1 (if bs.head? == some true then .gt else .lt) := by
  intro p
  constructor
  · intro i hi; have : i = 0 := by omega
    subst i; cases bs <;> rfl
  · cases bs with
    | nil => simp [axis,meth,c,h,sphere,List.zipIdx,cmp,compareSparseCanonicalLayer,List.compareLex,compare_entry]
    | cons b bs =>
      obtain ⟨ys,hy⟩ := axis_carbon b bs
      cases b <;> simp [axis,hy,meth,c,h,sphere,List.zipIdx,cmp,compareSparseCanonicalLayer,List.compareLex,compare_entry]
      rfl

private def sortedFork (bs : List Bool) (other : Tree) :=
  let a := axis false bs
  if cmp (sphere 1 [] a) (sphere 1 [] other) == .gt then c [a,other] else c [other,a]

private theorem sortedFork_stem (bs : List Bool) (t : Tree) :
    sortedFork bs (stem (bs.length+3) t) =
      if bs.head? == some true then c [axis false bs,stem (bs.length+3) t]
      else c [stem (bs.length+3) t,axis false bs] := by
  -- The child of the first methylene is itself a carbon with a methylene continuation.
  have actual := (senior_child bs [stem (bs.length+1) t,h,h] []).2
  unfold sortedFork
  change (if cmp (sphere 1 [] _) (sphere 1 [] (meth (c [stem (bs.length+1) t,h,h]))) == .gt then _ else _) = _
  rw [actual]
  cases bs.head? <;> simp_all

/-- At the positive fork of every positive-order witness the saturated alkyl
child is senior to the divalent chain. Their first child layers are C,H,H and C. -/
theorem pendant_sort (k : Nat) :
    First (stem (k+3) methyl) (branch (k+1)) 1 .gt := by
  obtain ⟨xs,hx⟩ := branch_carbon k
  intro p
  constructor
  · intro i hi
    have : i = 0 := by omega
    subst i; rfl
  · simp [stem,branch,hx,meth,c,h,sphere,List.zipIdx,cmp,compareSparseCanonicalLayer,List.compareLex,entry_self]

private theorem fork_order (bs : List Bool) (tail : Tree) :
    First (sortedFork bs (stem (bs.length+3) tail))
      (c [stem (bs.length+2) methyl,branch bs.length]) (depth bs+1) (order bs) := by
  rw [sortedFork_stem]
  by_cases first : bs.head? == some true
  · cases bs with
    | nil => simp at first
    | cons b bs =>
      have : b = true := by simpa using first
      subst b
      obtain ⟨xs,hx⟩ := axis_carbon true bs
      intro p
      constructor
      · intro i hi
        have : i = 0 ∨ i = 1 := by simp [depth] at hi; omega
        rcases this with rfl | rfl <;> simp [axis,stem,meth,branch,c,sphere,List.zipIdx]
      · simp [depth,order,axis,hx,stem,meth,h,c,sphere,List.zipIdx,cmp,
          compareSparseCanonicalLayer,List.compareLex,compare_entry]
        rfl
  · simp only [first]
    apply fork_step _ _ _ _ _ (axis_order bs)
    intro p i hi
    have bound := (depth_bounds bs).2
    have eq : stem (bs.length+3) tail = stem (bs.length+2) (meth tail) := by
      change meth (stem (bs.length+2) tail) = _
      generalize bs.length + 2 = n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg meth ih
    rw [eq]
    exact same_stem _ _ _ i (by omega) p

/-- Two junctions joined by two disjoint saturated paths. After entering a
junction along either ring edge there is exactly one forward ring edge. -/
private inductive Junction | term | donor deriving DecidableEq
private def pendant (k : Nat) :=
  stem (k+3) (c [stem (k+2) methyl,branch k])

private def walk (bs : List Bool) : Nat → Junction → List Junction → Tree
  | 0, _, _ => c []
  | n+1, j, seen =>
    if seen.contains j then c [] else
    match j with
    | .term => sortedFork bs (stem (bs.length+3) (walk bs n .donor (j :: seen)))
    | .donor => c [pendant bs.length,stem (bs.length+3) (walk bs n .term (j :: seen)),h]

/-- Moving the root along a ring CH₂ leaves its two hydrogens and the back
component on the incoming ray. Root histories of the forward components stay fixed. -/
private def move : Nat → Tree → Tree
  | 0, back => back
  | n+1, back => move n (meth back)

private theorem move_eq_stem (n : Nat) (back : Tree) : move n back = stem n back := by
  induction n generalizing back with
  | zero => rfl
  | succ n ih =>
    rw [move,ih]
    suffices ∀ t, stem n (meth t) = meth (stem n t) from this back
    clear ih
    induction n with
    | zero => intro; rfl
    | succ n ih => intro t; exact congrArg meth (ih t)

structure Rays where
  incoming : Tree
  pendant : Tree
  outgoing : Tree

/-- Cut the first ring path at the shared donor, keeping the occurrence tree
rooted originally at the cumulene terminus. The reverse traversal exchanges
the physical identities of the two ring neighbours. -/
def donorRays (bs : List Bool) : Rays :=
  let n := bs.length+3
  let otherHalf := stem n (walk bs 2 .donor [.term])
  let cutRoot := sortedFork bs otherHalf
  ⟨move n cutRoot, pendant bs.length, stem n (walk bs 1 .term [.donor,.term])⟩

private theorem fork_over_closure (v w : Tree) (vc : ∃ xs, v = c xs) :
    First (c [v,w]) (c []) 1 .gt := by
  obtain ⟨xs,rfl⟩ := vc
  intro p
  constructor
  · intro i lt; have : i = 0 := by omega
    subst i; rfl
  · simp [sphere,c,List.zipIdx,cmp,compareSparseCanonicalLayer,List.compareLex]

theorem ring_priorities (bs : List Bool) :
    First (donorRays bs).incoming (donorRays bs).pendant (depth bs+1+(bs.length+3)) (order bs) ∧
    First (donorRays bs).incoming (donorRays bs).outgoing (1+(bs.length+3)) .gt ∧
    First (donorRays bs).pendant (donorRays bs).outgoing (1+(bs.length+3)) .gt := by
  simp only [donorRays,move_eq_stem,pendant]
  refine ⟨stem_step _ _ _ (by omega) _ (fork_order _ _),?_,?_⟩
  · apply stem_step _ _ _ Nat.zero_lt_one
    change First (sortedFork bs _) (c []) 1 .gt
    rw [sortedFork_stem]
    split
    · apply fork_over_closure _ _ (axis_carbon ..)
    · apply fork_over_closure _ _ ⟨_,rfl⟩
  · exact stem_step _ _ _ Nat.zero_lt_one _ (fork_over_closure _ _ ⟨_,rfl⟩)

/-- Layer zero is the carbon adjacent to the donor. Each suppressed bond
before the nearest retained pair adds exactly one layer. When all are
suppressed, findIdx returns the total number of switches. -/
theorem first_decisive_sphere (bs : List Bool) :
    First (donorRays bs).incoming (donorRays bs).pendant (bs.findIdx id + bs.length + 5)
      (if bs.contains true then .gt else .lt) := by
  have index (xs : List Bool) : depth xs = xs.findIdx id + 1 := by
    induction xs with
    | nil => rfl
    | cons b xs ih => cases b <;> simp [depth,List.findIdx_cons,ih]
  have h := (ring_priorities bs).1
  rw [index] at h
  simpa only [order,show bs.findIdx id+1+1+(bs.length+3) = bs.findIdx id+bs.length+5 by omega] using h

private theorem layer_self (x : List CanonicalAtomicEntry) : cmp x x = .eq := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨p,z⟩ := a
    simpa [cmp,compareSparseCanonicalLayer,List.compareLex,entry_self] using ih

private theorem layers_prefix (xs a b : List (List CanonicalAtomicEntry)) :
    List.compareLex cmp (xs++a) (xs++b) = List.compareLex cmp a b := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.compareLex,layer_self,ih]

/-- Read the same path-indexed sparse Rule 1a entries as the public comparator. -/
def compareRays (n : Nat) (a b : Tree) : Ordering :=
  RawMolecule.compareSparseCanonicalLayers compareCIPAtomicLabel
    ((List.range n).map fun i => sphere i [] a) ((List.range n).map fun i => sphere i [] b)

private theorem first_decides {a b : Tree} {d n : Nat} {o : Ordering}
    (f : First a b d o) (strict : o ≠ .eq) (lt : d < n) : compareRays n a b = o := by
  obtain ⟨same,hit⟩ := f []
  obtain ⟨m,eq⟩ : ∃ m, n = (d+1)+m := ⟨n-(d+1),by omega⟩
  have pre : (List.range d).map (fun i => sphere i [] a) =
      (List.range d).map (fun i => sphere i [] b) :=
    List.map_congr_left (fun i hi => same i (List.mem_range.mp hi))
  simp only [compareRays,RawMolecule.compareSparseCanonicalLayers,eq,(show List.range (d+1+m) = _ from List.range_add),
    (show List.range (d+1) = _ from List.range_succ),List.map_append,List.map_cons,List.append_assoc,
    List.cons_append,List.nil_append,pre]
  rw [layers_prefix]
  simp only [List.compareLex,hit]
  cases o <;> simp_all

/-- Each ray from the shared donor begins at a real carbon. Its first
atomic-number entry already decides the comparison with the donor hydrogen. -/
private theorem carbon_over_hydrogen (bs : List Bool) :
    let rays := donorRays bs
    ∀ t ∈ [rays.incoming,rays.pendant,rays.outgoing], compareRays (2*bs.length+7) t h = .gt := by
  dsimp only
  intro t ht
  have atom (n : Nat) (v : Tree) : ∃ xs, stem (n+1) v = c xs := ⟨_,rfl⟩
  have hc : ∃ xs, t = c xs := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · simp only [donorRays,move_eq_stem]; apply atom
    · simp only [donorRays,pendant]; apply atom
    · simp only [donorRays]; apply atom
  obtain ⟨xs,rfl⟩ := hc
  apply first_decides (d := 0) _ (by decide) (by omega)
  intro p
  exact ⟨by omega, by simp [sphere,c,h,cmp,compareSparseCanonicalLayer,List.compareLex,compare_entry]; rfl⟩

/-- The four physical donor positions, independent of which occurrence is read. -/
inductive Neighbour | left | right | tether | hydrogen deriving DecidableEq, Repr

def frame? (bs : List Bool) (reverse : Bool) : Option (List Neighbour) := do
  let rays := donorRays bs
  let n := 2*bs.length+7
  guard ([rays.incoming,rays.pendant,rays.outgoing].all (fun t => compareRays n t h == .gt))
  guard (compareRays n rays.incoming rays.outgoing == .gt && compareRays n rays.pendant rays.outgoing == .gt)
  let (i,o) : Neighbour × Neighbour := if reverse then (.right,.left) else (.left,.right)
  match compareRays n rays.incoming rays.pendant with
  | .gt => return [i,.tether,o,.hydrogen]
  | .lt => return [.tether,i,o,.hydrogen]
  | .eq => none

theorem frame_eq (bs : List Bool) (reverse : Bool) :
    let (i,o) : Neighbour × Neighbour := if reverse then (.right,.left) else (.left,.right)
    frame? bs reverse = some (if bs.contains true then [i,.tether,o,.hydrogen] else [.tether,i,o,.hydrogen]) := by
  obtain ⟨a,b,c⟩ := ring_priorities bs
  have bd := (depth_bounds bs).2
  have strict : order bs ≠ .eq := by unfold order; split <;> decide
  have hyd := carbon_over_hydrogen bs
  simp only [frame?,List.all_eq_true.mpr (fun t ht => beq_iff_eq.mpr (hyd t ht)),first_decides a strict (by omega : _ < 2*bs.length+7),
    first_decides b (by decide) (by omega : _ < 2*bs.length+7),
    first_decides c (by decide) (by omega : _ < 2*bs.length+7)]
  unfold order
  cases reverse <;> cases bs.contains true <;> rfl
private def role : Neighbour → Nat
  | .left => 0 | .right => 1 | .tether => 2 | .hydrogen => 3

/-- Evaluate both occurrences independently, then use the production terminal
geometry (including its mirrored reference orders) on the witness frame. -/
def descriptorIn? (geom : Nat → Option CartesianPoint3) (bs : List Bool) : Option BlueBookP91.Descriptor := do
  let a ← frame? bs false
  let b ← frame? bs true
  let k := bs.length
  guard ((molecule k).atomZAt (far k+1) > (molecule k).atomZAt (carbonCount k))
  let planar := bs.length % 2 == 1
  RingAlkeneAuxiliary.descriptorOfCumuleneEnds? geom planar
    4 5 (6,7,.hands (a.map role) (b.map role)) (8,9,.ranked)

def descriptor? (bs : List Bool) := descriptorIn? (observed bs.length) bs

theorem all_orders (bs : List Bool) :
    descriptor? bs = some (if bs.length % 2 == 1 then
      (if bs.contains true then .seqTrans else .seqCis)
    else (if bs.contains true then .lowercaseM else .lowercaseP)) := by
  unfold descriptor? descriptorIn?
  have z := far_elements bs.length
  rw [frame_eq bs false,frame_eq bs true,observed_eq]
  simp only [Prod.mk.injEq] at z
  simp only [z.1,z.2]
  cases bs.length % 2 == 1 <;> cases bs.contains true <;> decide +kernel

/-- A reflection reverses the planar sequence label and preserves the
pseudoasymmetric axial label for every assignment of the interior copies. -/
theorem mirror_all_orders (bs : List Bool) :
    descriptorIn? (LocalizedGenericMarkedRecalculation.mirror (observed bs.length)) bs =
      some (if bs.length % 2 == 1 then
        (if bs.contains true then .seqCis else .seqTrans)
      else (if bs.contains true then .lowercaseM else .lowercaseP)) := by
  unfold descriptorIn?
  have z := far_elements bs.length
  rw [frame_eq bs false,frame_eq bs true,observed_eq]
  simp only [Prod.mk.injEq] at z
  simp only [z.1,z.2]
  cases bs.length % 2 == 1 <;> cases bs.contains true <;> decide +kernel

/-- Enumerate physical interior bonds from the ring end, leaving both terminal
bonds fixed. Membership in `suppressed` removes both directed π duplicates. -/
def reading (k : Nat) (suppressed : Finset (Fin k)) :=
  descriptor? (List.ofFn fun i : Fin k => decide (i ∉ suppressed))

/-- The minimum number of suppressed interior bonds that changes the descriptor
is exactly k. This quantifies over every subset for every positive order. -/
theorem changes_iff_full (k : Nat) (positive : 0 < k) (s : Finset (Fin k)) :
    reading k s ≠ reading k ∅ ↔ s = Finset.univ := by
  have member (u : Finset (Fin k)) :
      true ∈ (List.ofFn fun i : Fin k => decide (i ∉ u)) ↔ u ≠ Finset.univ := by
    simp [Finset.eq_univ_iff_forall]
  have nonempty : (∅ : Finset (Fin k)) ≠ Finset.univ := by
    intro eq
    have hi : (⟨0,positive⟩ : Fin k) ∈ (∅ : Finset (Fin k)) := eq ▸ Finset.mem_univ _
    simp at hi
  simp only [reading,all_orders,List.length_ofFn,List.contains_iff_mem,member]
  by_cases full : s = Finset.univ <;> cases k%2 == 1 <;> simp [full, nonempty]

/-- Read a set of physical interior bonds in their orientation away from the
ring terminus. A terminal, reversed or unrelated edge gives no reading. -/
def descriptorOnBonds? (k : Nat) (suppressed : Finset (Nat × Nat)) : Option Descriptor := do
  let es := interior k
  guard (suppressed ⊆ es.toFinset)
  descriptor? (es.map fun e => decide (e ∉ suppressed))

/-- Exact order stated directly on the actual molecular bond identifiers.
Every proper subset is indistinguishable from retaining all interior copies. -/
theorem physical_changes_iff (k : Nat) (positive : 0 < k) (s : Finset (Nat × Nat))
    (admitted : s ⊆ (interior k).toFinset) :
    descriptorOnBonds? k s ≠ descriptorOnBonds? k ∅ ↔ s = (interior k).toFinset := by
  have len : (interior k).length = k := by rw [(physical_switches k).1]; simp
  have member (u : Finset (Nat × Nat)) (h : u ⊆ (interior k).toFinset) :
      true ∈ ((interior k).map (fun e => decide (e ∉ u))) ↔ u ≠ (interior k).toFinset := by
    simp only [List.mem_map,decide_eq_true_eq]
    constructor
    · rintro ⟨e,he,hu⟩ rfl
      exact hu (List.mem_toFinset.mpr he)
    · intro unequal
      by_contra! all
      exact unequal (Finset.Subset.antisymm h (fun e he => all e (List.mem_toFinset.mp he)))
  have e0 : (0+1,0+2) ∈ interior k := by
    rw [(physical_switches k).1]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr positive,rfl⟩
  have diff : (∅ : Finset (Nat × Nat)) ≠ (interior k).toFinset := by
    intro eq
    have he := List.mem_toFinset.mpr e0
    rw [← eq] at he
    exact Finset.notMem_empty _ he
  have ok (u : Finset (Nat × Nat)) (hu : u ⊆ (interior k).toFinset) :
      descriptorOnBonds? k u = descriptor? ((interior k).map fun e => decide (e ∉ u)) := by
    simp [descriptorOnBonds?,hu]
  rw [ok s admitted,ok ∅ (Finset.empty_subset _),all_orders,all_orders]
  simp only [List.length_map,len,List.contains_iff_mem,member s admitted,member ∅ (Finset.empty_subset _)]
  by_cases eq : s = (interior k).toFinset <;> cases k % 2 == 1 <;> simp [eq,diff]

/-- The Boolean observation asks whether suppressing the listed physical bonds
changes the descriptor from its baseline. -/
def changed (k : Nat) (s : List (Fin k)) : Bool :=
  decide (reading k s.toFinset ≠ reading k ∅)

/-- The full face has coefficient one in the Boolean Möbius transform. Every
proper face has coefficient zero, including the empty face. -/
theorem interaction_exact (k : Nat) (positive : 0 < k) (face : List (Fin k)) (nd : face.Nodup) :
    RingCorePolicyChange.interaction (changed k) face = decide (face.toFinset = Finset.univ) := by
  have zero (l : List (Fin k)) : RingCorePolicyChange.interaction (fun _ => false) l = false := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [RingCorePolicyChange.interaction,ih]
  have proper (s : List (Fin k)) (hs : s.Sublist face) (lt : s.length < face.length) :
      changed k s = false := by
    have card := Finset.card_le_card (Finset.subset_univ face.toFinset)
    rw [List.toFinset_card_of_nodup nd,Finset.card_univ,Fintype.card_fin] at card
    have small : s.toFinset ≠ Finset.univ := by
      intro eq
      have n := congrArg Finset.card eq
      rw [List.toFinset_card_of_nodup (nd.sublist hs),Finset.card_univ,Fintype.card_fin] at n
      omega
    simp [changed,changes_iff_full k positive,small]
  have iff := RingCorePolicyChange.interaction_top_iff (changed k) (fun _ => false) face proper
  rw [zero] at iff
  simp only [changed,changes_iff_full k positive] at iff
  cases eq : RingCorePolicyChange.interaction (changed k) face <;>
    by_cases full : face.toFinset = Finset.univ <;> simp_all

end Priority

end TetraStereo.Examples.CumuleneRingFamily
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.ring_subdivision
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.atom_count
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.Priority.ring_priorities
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.Priority.all_orders
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.Priority.changes_iff_full
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.physical_switches
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.Priority.mirror_all_orders
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.Priority.interaction_exact
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.ring_exchange
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.Priority.first_decisive_sphere
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.Priority.physical_changes_iff
