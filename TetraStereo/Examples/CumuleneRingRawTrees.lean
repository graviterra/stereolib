import TetraStereo.Examples.CumuleneRingFamily

/-! Molecular incidence and occurrence-tree refinement for the subdivided ring.
A run of consecutively numbered atoms contributes one contiguous block of
bonds. Keeping these blocks intact lets the same incidence proof handle
arbitrary subdivision lengths. -/
namespace TetraStereo.Examples.CumuleneRingFamily
open OneCenter Engine
namespace RawTrees
open private run r start path bonds carbonBonds carbonSpec hydrogenParents carbonCount fork run_edges
  TetraStereo.Examples.CumuleneRingFamily.donor from TetraStereo.Examples.CumuleneRingFamily

private def edge (t : ParsedBondKind) (a b : Nat) : RawBond := ⟨a,b,t⟩
private def straight (t : ParsedBondKind) (a n : Nat) :=
  (List.range n).map (fun i => edge t (a+i) (a+i+1))
private def fromVertex (t : ParsedBondKind) (v a n : Nat) :=
  [edge t v a] ++ straight t a n
private def between (v a n w : Nat) :=
  fromVertex .single v a n ++ [edge .single (a+n) w]

private theorem bonds_run (t : ParsedBondKind) (a n : Nat) :
    bonds t (run a (n+1)) = straight t a n := by
  simp [bonds,run_edges,straight,edge,Function.comp_def]
private theorem bonds_start (t : ParsedBondKind) (v a n : Nat) :
    bonds t (v :: run a (n+1)) = fromVertex t v a n := by
  have h : run a (n+1) = a :: run (a+1) n := by
    simp [run,List.range_succ_eq_map,List.map_map,Function.comp_def,Nat.add_right_comm,Nat.add_assoc]
  unfold fromVertex
  rw [← bonds_run]
  change bonds t (v :: run a (n+1)) = _ :: bonds t (run a (n+1))
  rw [h]; rfl

private theorem bonds_end (t : ParsedBondKind) (v : Nat) (xs : List Nat) (w : Nat) :
    bonds t ((v :: xs) ++ [w]) = bonds t (v :: xs) ++ [edge t ((v :: xs).getLast (by simp)) w] := by
  induction xs generalizing v with
  | nil => rfl
  | cons a xs ih => exact congrArg (_ :: ·) (ih a)

private theorem bonds_between (v a n w : Nat) :
    bonds .single (v :: (run a (n+1) ++ [w])) = between v a n w := by
  change bonds .single ((v :: run a (n+1)) ++ [w]) = _
  rw [bonds_end,bonds_start]
  have h : run a (n+1) = run a n ++ [a+n] := by simp [run,List.range_succ]
  simp [between,h]

private def blocks (k : Nat) :=
  let n := k+2
  straight .double 0 (k+2) ++
    (between 0 (start k 0) n (TetraStereo.Examples.CumuleneRingFamily.donor k) ++ between 0 (start k 1) n (TetraStereo.Examples.CumuleneRingFamily.donor k) ++
     between (TetraStereo.Examples.CumuleneRingFamily.donor k) (start k 2) n (fork k) ++ fromVertex .single (fork k) (start k 3) n ++
     fromVertex .single (fork k) (start k 4) (k+1) ++ [edge .single (far k) (far k+1)])

private theorem carbon_blocks (k : Nat) : carbonBonds k = blocks k := by
  simp only [carbonBonds,blocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.cons_append,List.nil_append,path,r,bonds_run,bonds_between,bonds_start]
  rfl

private def writtenH (k : Nat) := (hydrogenParents k).zipIdx.map fun (p,i) =>
  edge .single p (carbonCount k+i)

theorem bond_table (k : Nat) : (molecule k).bonds = blocks k ++ writtenH k := by
  change carbonBonds k ++ _ = _
  rw [carbon_blocks]; rfl

private theorem parent_lt (k p : Nat) (hp : p ∈ hydrogenParents k) : p < carbonCount k := by
  simp [hydrogenParents,run] at hp
  simp [carbonCount,start,r,TetraStereo.Examples.CumuleneRingFamily.donor,far] at *
  grind

private theorem hydrogen_count (k : Nat) : (hydrogenParents k).length = 8*k+35 := by
  simp [hydrogenParents,run,r,List.length_flatMap,Function.comp_def,List.map_const']
  omega

/-- Every physical edge, including every explicit hydrogen edge, has two
distinct in-range endpoints. Exactly the edges internal to the numbered
axis carry a double bond. -/
theorem edge_spec (k : Nat) (e : RawBond) (he : e ∈ (molecule k).bonds) :
    (molecule k).BondEndpointsOK e ∧
    e.kind = (if e.source ≤ far k ∧ e.target ≤ far k then .double else .single) := by
  rw [bond_table] at he
  rcases List.mem_append.mp he with hc | hh
  · simp [blocks,between,fromVertex,straight] at hc
    simp only [RawMolecule.BondEndpointsOK,atom_count]
    rcases hc with _ | _ <;>
      simp [edge,start,r,TetraStereo.Examples.CumuleneRingFamily.donor,fork,far] at * <;> grind (splits := 48)
  · obtain ⟨⟨p,i⟩,hi,rfl⟩ := List.mem_map.mp hh
    have idx := List.mem_zipIdx hi
    have hp := parent_lt k p (List.fst_mem_of_mem_zipIdx hi)
    rw [hydrogen_count] at idx
    simp [RawMolecule.BondEndpointsOK,edge,atom_count,far,carbonCount,start,r] at *
    omega

theorem wellFormed (k : Nat) : (molecule k).WellFormed := fun e he => (edge_spec k e he).1

private theorem mapM_total {α β : Type} (f : α → Option β) (xs : List α)
    (all : ∀ x ∈ xs, ∃ v, f x = some v) : ∃ vs, xs.mapM f = some vs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨v,hv⟩ := all x (by simp)
    obtain ⟨vs,hvs⟩ := ih (fun y hy => all y (by simp [hy]))
    exact ⟨v::vs,by simp [List.mapM_cons,hv,hvs]⟩

open AuthoritativeCIPMoleculeCursorRanking in
private theorem raw_total (m : RawMolecule) (wf : m.WellFormed) (p : Nat) (hp : p < m.atomCount)
    (n : RawMolecule.CanonicalBranchNode) (generated : CanonicalCenterTreeNode m p n)
    (fuel : Nat) (room : m.atomCount < fuel+n.history.length) :
    ∃ t, RingCoreCopies.occurrenceTree? m fuel n = some t := by
  induction fuel generalizing n with
  | zero =>
    have forced : n.forcedLeaf = true := by
      cases h : n.provenance with
      | realAtom =>
        have := generated.real_history_length_le_atomCount hp wf h
        omega
      | _ => simp [RawMolecule.CanonicalBranchNode.forcedLeaf,h]
    exact ⟨.node n .nil,by simp [RingCoreCopies.occurrenceTree?,RawMolecule.canonicalTerminal,forced]⟩
  | succ fuel ih =>
    obtain ⟨cs, children⟩ := mapM_total (RingCoreCopies.occurrenceTree? m fuel) (m.canonicalChildren n)
      (fun c hc => ih c (.child generated hc) (by rw [m.canonicalChildren_history n c hc]; simp; omega))
    exact ⟨.node n (.ofList cs),by simp [RingCoreCopies.occurrenceTree?,children]⟩

/-- The actual production fuel suffices at every root of every family member.
A repeated atom ends a path, and each real step consumes a fresh atom. -/
theorem raw_tree_exists (k p : Nat) (hp : p < (molecule k).atomCount) :
    ∃ t, RingCoreCopies.occurrenceTree? (molecule k) ((molecule k).atomCount+2) (canonicalCenterRoot p) = some t :=
  raw_total _ (wellFormed k) p hp _ .root _ (by simp [canonicalCenterRoot])

/-- Actual single and double bonds incident to an atom, in bond-table order. -/
private def incident (v : Nat) (e : RawBond) : Option (Nat × ParsedBondKind) :=
  if e.source = v then some (e.target,e.kind)
  else if e.target = v then some (e.source,e.kind) else none

private def slots (t : ParsedBondKind) (a n v : Nat) : List (Nat × ParsedBondKind) :=
  (if a < v ∧ v ≤ a+n then [(v-1,t)] else []) ++
  (if a ≤ v ∧ v < a+n then [(v+1,t)] else [])

private theorem straight_slots (t : ParsedBondKind) (a n v : Nat) :
    (straight t a n).filterMap (incident v) = slots t a n v := by
  induction n with
  | zero => simp [straight,slots]
  | succ n ih =>
    have eq : straight t a (n+1) = straight t a n ++ [edge t (a+n) (a+n+1)] := by
      simp [straight,List.range_succ]
    rw [eq,List.filterMap_append,ih]
    simp only [slots,incident,edge,List.filterMap_cons,List.filterMap_nil]
    by_cases h : v = a+n
    · subst v
      by_cases hn : n = 0 <;> simp_all
    · by_cases h' : v = a+n+1
      · subst v
        simp [Nat.add_assoc]
      · have hi : (a < v ∧ v ≤ a+(n+1)) ↔ a < v ∧ v ≤ a+n := by omega
        have hj : (a ≤ v ∧ v < a+(n+1)) ↔ a ≤ v ∧ v < a+n := by omega
        simp [hi,hj,Ne.symm h,Ne.symm h']

private def edgeSlot (t : ParsedBondKind) (a b v : Nat) : List (Nat × ParsedBondKind) :=
  (incident v (edge t a b)).toList

private def armSlots (v a n w q : Nat) :=
  edgeSlot .single v a q ++ slots .single a n q ++ edgeSlot .single (a+n) w q

private theorem singleton_slot (t : ParsedBondKind) (a b q : Nat) :
    [edge t a b].filterMap (incident q) = edgeSlot t a b q := by
  unfold edgeSlot
  cases h : incident q (edge t a b) <;> simp [h]

private theorem between_slots (v a n w q : Nat) :
    (between v a n w).filterMap (incident q) = armSlots v a n w q := by
  simp only [between,fromVertex,armSlots,List.filterMap_append,straight_slots,singleton_slot]

private def heavyRow (k v : Nat) :=
  let n := k+2
  slots .double 0 n v ++
    (armSlots 0 (start k 0) n (TetraStereo.Examples.CumuleneRingFamily.donor k) v ++
     armSlots 0 (start k 1) n (TetraStereo.Examples.CumuleneRingFamily.donor k) v ++
     armSlots (TetraStereo.Examples.CumuleneRingFamily.donor k) (start k 2) n (fork k) v ++
     (edgeSlot .single (fork k) (start k 3) v ++
      slots .single (start k 3) n v) ++
     (edgeSlot .single (fork k) (start k 4) v ++
      slots .single (start k 4) (k+1) v) ++
      edgeSlot .single (far k) (far k+1) v)

/-- The inverse of raw carbon-bond enumeration. It computes every incident
record at any physical vertex using a fixed number of interval tests. -/
theorem heavy_incidence (k v : Nat) :
    (carbonBonds k).filterMap (incident v) = heavyRow k v := by
  rw [carbon_blocks]
  simp only [blocks,heavyRow,List.filterMap_append,between_slots,straight_slots,fromVertex,singleton_slot]

private def bondClass (k u v : Nat) : ParsedBondKind :=
  if u ≤ far k ∧ v ≤ far k then .double else .single

private theorem directed_class (k u v : Nat) :
    (molecule k).directedBondOrder u v =
      if (molecule k).bonds.any (fun b => b.directedConnects u v) then (bondClass k u v).order else 0 := by
  let bs := (molecule k).bonds
  have go (es : List RawBond) (ok : ∀ b ∈ es, b ∈ bs) (z : Nat) :
      es.foldl (fun n (b : RawBond) => if b.directedConnects u v then max n b.kind.order else n) z =
      if es.any (fun b => b.directedConnects u v) then max z (bondClass k u v).order else z := by
    induction es generalizing z with
    | nil => rfl
    | cons b es ih =>
      have rest := ih (fun e he => ok e (by simp [he]))
      obtain spec := (edge_spec k b (ok b (by simp))).2
      simp only [List.foldl_cons,List.any_cons]
      by_cases c : b.directedConnects u v
      · obtain ⟨hu,hv⟩ : b.source = u ∧ b.target = v := by simpa [RawBond.directedConnects] using c
        simp only [hu,hv] at spec
        change b.kind = bondClass k u v at spec
        simp [c,rest,spec]
      · simp [c,rest]
  simpa [RawMolecule.directedBondOrder,bs] using go bs (fun _ h => h) 0

private theorem physical_order (k : Nat) (b : RawBond) (hb : b ∈ (molecule k).bonds) :
    (molecule k).bondOrder b.source b.target = b.kind.order := by
  obtain ⟨form,kind⟩ := edge_spec _ _ hb
  have diff := form.2.2
  have hit : (molecule k).bonds.any (fun e => e.directedConnects b.source b.target) := by
    exact List.any_eq_true.mpr ⟨b,hb,by simp [RawBond.directedConnects]⟩
  simp only [RawMolecule.bondOrder,if_neg diff,directed_class,hit,if_true]
  have sym : bondClass k b.target b.source = bondClass k b.source b.target := by simp [bondClass,and_comm]
  rw [sym,show b.kind = bondClass k b.source b.target from kind]
  split <;> simp

private theorem ordinary (k : Nat) : RingEndocyclicCoreCut.OrdinaryOrders (molecule k) := by
  apply RingEndocyclicCoreCut.ordinary_of_no_oxygen
  intro spec h
  simp [molecule] at h
  rcases h with ⟨i,_,rfl⟩ | h
  · unfold carbonSpec
    split <;> (try split) <;> decide
  · obtain rfl := h.2
    decide

open RawMolecule (CanonicalBranchNode CanonicalSourceTree)
open private RingEndocyclicCoreCut.bond_order from TetraStereo.Engine.RingEndocyclicCoreCut

/-- Consecutive methylenes each own two consecutive explicit hydrogens. -/
private def hPairs (a h : Nat) : Nat → List RawBond
  | 0 => []
  | n+1 => hPairs a h n ++ [edge .single (a+n) (h+2*n),edge .single (a+n) (h+2*n+1)]

private def hydrogenBondsAt (base offset : Nat) (ps : List Nat) :=
  (ps.zipIdx offset).map fun (v,i) => edge .single v (base+i)

private theorem hydrogen_append (b i : Nat) (ps qs : List Nat) :
    hydrogenBondsAt b i (ps++qs) =
      hydrogenBondsAt b i ps ++ hydrogenBondsAt b (i+ps.length) qs := by
  simp [hydrogenBondsAt,List.zipIdx_append]

private theorem doubled_run (b i a n : Nat) :
    hydrogenBondsAt b i ((run a n).flatMap (fun v => [v,v])) = hPairs a (b+i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show run a (n+1) = run a n ++ [a+n] by simp [run,List.range_succ],
      List.flatMap_append,hydrogen_append,ih]
    simp [hPairs,hydrogenBondsAt,run,List.length_flatMap,Function.comp_def,List.map_const',
      List.zipIdx_cons,Nat.add_assoc,two_mul,Nat.mul_two]

private def headH (k : Nat) := [far k,TetraStereo.Examples.CumuleneRingFamily.donor k,far k+1,far k+1,far k+1]
private def tailH (k : Nat) :=
  let b := start k 4 + k
  [start k 4-1,b,b,b+1,b+1,b+1]

private theorem hydrogen_blocks (k : Nat) : writtenH k =
    hydrogenBondsAt (carbonCount k) 0 (headH k) ++
    hPairs (start k 0) (carbonCount k+5) (4*r k) ++
    hydrogenBondsAt (carbonCount k) (5+2*(4*r k)) (tailH k) := by
  change hydrogenBondsAt _ 0 _ = _
  have eq : hydrogenParents k = (headH k ++ (run (start k 0) (4*r k)).flatMap (fun v => [v,v])) ++ tailH k := by
    simp [headH,tailH,hydrogenParents,List.append_assoc]
  rw [eq,hydrogen_append,hydrogen_append,doubled_run]
  simp [headH,run,List.length_flatMap,Function.comp_def,List.map_const',Nat.mul_comm]
  congr 1; omega

private def pairRow (a h n v : Nat) : List (Nat × ParsedBondKind) :=
  if a ≤ v ∧ v < a+n then [(h+2*(v-a),.single),(h+2*(v-a)+1,.single)] else
  if h ≤ v ∧ v < h+2*n then [(a+(v-h)/2,.single)] else []

private theorem pairs_row (a h n v : Nat) (apart : a+n ≤ h) :
    (hPairs a h n).filterMap (incident v) = pairRow a h n v := by
  induction n with
  | zero => simp [hPairs,pairRow]; split_ifs <;> first | rfl | omega
  | succ n ih =>
    rw [hPairs,List.filterMap_append,ih (by omega)]
    simp only [pairRow,List.filterMap_cons,List.filterMap_nil,incident,edge]
    split_ifs <;> simp_all <;> omega

private def hydrogenRow (k v : Nat) :=
  (hydrogenBondsAt (carbonCount k) 0 (headH k)).filterMap (incident v) ++
  pairRow (start k 0) (carbonCount k+5) (4*r k) v ++
  (hydrogenBondsAt (carbonCount k) (5+2*(4*r k)) (tailH k)).filterMap (incident v)

/-- Both end blocks have constant size. The middle block locates *both*
physical H atoms at a carbon or the unique parent of any H by its ID. -/
private theorem hydrogen_incidence (k v : Nat) :
    (writtenH k).filterMap (incident v) = hydrogenRow k v := by
  have apart : start k 0 + 4*r k ≤ carbonCount k+5 := by simp [start,carbonCount]; omega
  simp only [hydrogen_blocks,List.filterMap_append,pairs_row _ _ _ _ apart,hydrogenRow]

private def row (k v : Nat) :=
  heavyRow k v ++ hydrogenRow k v

private theorem full_row (k v : Nat) :
    (molecule k).bonds.filterMap (incident v) = row k v := by
  change (carbonBonds k ++ writtenH k).filterMap _ = _
  rw [List.filterMap_append,heavy_incidence,hydrogen_incidence]; rfl

-- Resolve inequalities only after exposing the affine locations of the atom
-- blocks. No enumeration over k or over the atom table is involved.
local macro "reduce_row" : tactic => `(tactic|
  simp (config := {maxSteps := 100000}) (disch := omega) [ite_true,ite_false,if_pos,if_neg,row,heavyRow,armSlots,edgeSlot,slots,hydrogenRow,hydrogenBondsAt,
    headH,tailH,pairRow,List.filterMap_cons,incident,edge,start,r,carbonCount,
    TetraStereo.Examples.CumuleneRingFamily.donor,fork,far,Nat.add_assoc] <;> (try omega))

private theorem axis_row (k v : Nat) (lo : 0 < v) (hi : v < k+2) :
    row k v = [(v-1,.double),(v+1,.double)] := by reduce_row

private theorem terminal_row (k : Nat) : row k 0 =
    [(1,.double),(start k 0,.single),(start k 1,.single)] := by reduce_row

private theorem far_row (k : Nat) : row k (far k) =
    [(far k-1,.double),(far k+1,.single),(carbonCount k,.single)] := by reduce_row

private theorem methyl_row (k : Nat) : row k (far k+1) =
    [(far k,.single),(carbonCount k+2,.single),(carbonCount k+3,.single),(carbonCount k+4,.single)] := by reduce_row

private abbrev shared := TetraStereo.Examples.CumuleneRingFamily.donor

private theorem donor_row (k : Nat) : row k (shared k) =
    ([(start k 1-1),(start k 2-1),start k 2,carbonCount k+1].map (·, .single)) := by
  unfold shared; reduce_row

private theorem fork_row (k : Nat) : row k (fork k) =
    ([start k 3-1,start k 3,start k 4].map (·, .single)) := by reduce_row

private def firstH (k v : Nat) := carbonCount k+5+2*(v-start k 0)
private def pathRow (k v previous next : Nat) :=
  [previous,next,firstH k v,firstH k v+1].map (·, ParsedBondKind.single)

private def startJunction (k arm : Nat) := if arm < 2 then 0 else if arm = 2 then shared k else fork k
private def endJunction (k arm : Nat) := if arm < 2 then shared k else fork k

set_option maxHeartbeats 5000000 in
/-- Each internal methylene has exactly one continuing carbon and two
hydrogens in either direction. Both terminal transitions of every ring
subdivision are included. -/
private theorem stem_row (k arm j : Nat) (ha : arm < 4) (hj : j < k+3)
    (notMethyl : arm = 3 → j ≠ k+2) :
    let a := start k arm
    let v := a+j
    row k v = pathRow k v (if j=0 then startJunction k arm else v-1)
      (if j=k+2 then endJunction k arm else v+1) := by
  dsimp only
  interval_cases arm <;> by_cases first : j=0 <;> by_cases last : j=k+2 <;>
    first | omega | (simp only [pathRow,firstH,startJunction,endJunction,shared]; reduce_row)

private theorem alkyl_tip_row (k : Nat) :
    let v := start k 4-1
    row k v = [v-1,firstH k v,firstH k v+1,carbonCount k+5+8*r k].map (·,ParsedBondKind.single) := by
  simp only [firstH]; reduce_row

private theorem branch_row (k j : Nat) (hj : j < k) :
    let a := start k 4
    row k (a+j) = [if j=0 then fork k else a+j-1,a+j+1].map (·,ParsedBondKind.single) := by
  dsimp only
  by_cases h : j=0 <;> reduce_row

private theorem ethyl_row (k : Nat) :
    let a := start k 4
    let h := carbonCount k+5+8*r k
    row k (a+k) = [if k=0 then fork k else a+k-1,a+k+1,h+1,h+2].map (·,ParsedBondKind.single) ∧
    row k (a+k+1) = [a+k,h+3,h+4,h+5].map (·,ParsedBondKind.single) := by
  dsimp only
  by_cases h : k=0 <;> reduce_row

private def seeds (p : Nat × ParsedBondKind) :=
  (List.range p.2.order).map (fun i => (p.1,i))

private theorem copies (k : Nat) (n : CanonicalBranchNode) :
    (molecule k).canonicalChildCopies n =
      RawMolecule.eraseCanonicalParentCopy n.parent ((row k n.atom).flatMap seeds) := by
  rw [← full_row]
  unfold RawMolecule.canonicalChildCopies
  apply congrArg (RawMolecule.eraseCanonicalParentCopy n.parent)
  rw [List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  apply List.flatMap_congr
  intro b hb
  have order := physical_order k b hb
  have written := RingEndocyclicCoreCut.bond_order (molecule k) (ordinary k) n
  by_cases src : b.source = n.atom
  · rw [src] at order
    simp [src,incident,seeds,written,order]
  · by_cases dst : b.target = n.atom
    · rw [dst,(molecule k).bondOrder_symm] at order
      simp [src,dst,incident,seeds,written,order]
    · simp [src,dst,incident]

private theorem remove_parent (v : Nat) (xs : List (Nat × Nat)) :
    RawMolecule.eraseCanonicalParentCopy v xs = xs.erase (v,0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    by_cases eq : a = v ∧ b = 0
    · obtain ⟨rfl,rfl⟩ := eq
      simp [RawMolecule.eraseCanonicalParentCopy]
    · simp [RawMolecule.eraseCanonicalParentCopy,eq,ih,beq_iff_eq]

/-- Read neighbouring nuclei from the subdivided skeleton. Copy zero records
a physical edge. A nonzero copy always terminates, including on the edge
towards the parent. A real edge to a visited nucleus terminates a cycle. -/
private def successors (k : Nat) (n : CanonicalBranchNode) : List CanonicalBranchNode :=
  if n.forcedLeaf then [] else
    (((row k n.atom).flatMap seeds).erase (n.parent,0)).map fun (v,i) =>
      {atom := v, parent := n.atom, history := v :: n.history,
       provenance := if i != 0 then .multipleBondDuplicate n.depth
         else if n.history.contains v then .ringDuplicate (RawMolecule.canonicalHistoryDistance n v)
         else .realAtom}

theorem children_eq (k : Nat) (n : CanonicalBranchNode) :
    (molecule k).canonicalChildren n = successors k n := by
  simp only [RawMolecule.canonicalChildren,successors,copies,remove_parent]

/-- Independent tree on physical atom IDs. It uses the skeleton rows,
explicit hydrogen parents and branch-local history, and never queries the
raw molecule or any canonical occurrence-tree builder. -/
def unfoldRows (k : Nat) : Nat → CanonicalBranchNode → CanonicalSourceTree
  | 0, n => .node n .nil
  | d+1, n => .node n (.ofList ((successors k n).map (unfoldRows k d)))

private theorem mapM_result {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (same : ∀ x y, f x = some y → y = g x) (ys : List β) (success : xs.mapM f = some ys) :
    ys = xs.map g := by
  induction xs generalizing ys with
  | nil => simpa using success.symm
  | cons x xs ih =>
    cases h : f x with
    | none => simp [List.mapM_cons,h] at success
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons,h,ht] at success
      | some ts =>
        simp [List.mapM_cons,h,ht] at success
        rw [← success,same x y h,ih ts ht]; rfl

private theorem unfold_eq_of_some (k d : Nat) (n : CanonicalBranchNode) (t : CanonicalSourceTree)
    (read : RingCoreCopies.occurrenceTree? (molecule k) d n = some t) : t = unfoldRows k d n := by
  induction d generalizing n t with
  | zero =>
    simp only [RingCoreCopies.occurrenceTree?] at read
    split at read <;> simp_all [unfoldRows]
  | succ d ih =>
    simp only [RingCoreCopies.occurrenceTree?,children_eq] at read
    cases h : (successors k n).mapM (RingCoreCopies.occurrenceTree? (molecule k) d) with
    | none => simp [h] at read
    | some cs =>
      have hc := mapM_result _ _ _ ih _ h
      simp [h] at read
      rw [← read,hc]; rfl

/-- Equality of entire source trees, with every occurrence's physical atom,
parent, complete root history, provenance, and sibling order. The finite fuel
is exactly that of the general raw reader, for every root and every order. -/
theorem raw_tree_eq_unfoldRows (k p : Nat) (hp : p < (molecule k).atomCount) :
    RingCoreCopies.occurrenceTree? (molecule k) ((molecule k).atomCount+2) (canonicalCenterRoot p) =
      some (unfoldRows k ((molecule k).atomCount+2) (canonicalCenterRoot p)) := by
  obtain ⟨t,read⟩ := raw_tree_exists k p hp
  exact read.trans (congrArg some (unfold_eq_of_some _ _ _ _ read))

end RawTrees
end TetraStereo.Examples.CumuleneRingFamily

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.raw_tree_exists
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.raw_tree_eq_unfoldRows
