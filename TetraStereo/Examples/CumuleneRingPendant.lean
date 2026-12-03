import TetraStereo.Examples.CumuleneRingReturn

/-! A rank on the exterior forest moves the low-numbered fork between the
tether and its two arms. Every forward exterior edge then raises rank, so
one invariant excludes every spurious ring closure, including at hydrogen. -/
namespace TetraStereo.Examples.CumuleneRingFamily.RawTrees
open OneCenter Engine RawMolecule
open private readRay read_next child singles atom_h paired_h_row from TetraStereo.Examples.CumuleneRingReturn
open private row heavyRow hydrogenRow armSlots slots edgeSlot incident edge headH tailH pairRow
  hydrogenBondsAt firstH stem_row pathRow startJunction endJunction shared alkyl_tip_row fork_row ethyl_row branch_row
  from TetraStereo.Examples.CumuleneRingRawTrees
open private r start carbonCount fork TetraStereo.Examples.CumuleneRingFamily.donor from TetraStereo.Examples.CumuleneRingFamily
open private Priority.stem Priority.c Priority.h Priority.meth Priority.methyl Priority.branch Priority.pendant
  from TetraStereo.Examples.CumuleneRingFamily

private def rank (k v : Nat) := if v = fork k then start k 3 else if start k 3 ≤ v then v+1 else v

private def Realizes (k prev v : Nat) (t : Priority.Tree) := ∀ d (p : CanonicalBranchNode),
  (molecule k).atomCount+1 ≤ d+rank k v → p.atom = v → p.parent = prev → p.provenance = .realAtom →
  (∀ x ∈ p.history, rank k x ≤ rank k v) → readRay k d p = t

/-- Certification is compositional. Single-bond children are checked in
written order, with strictly increasing rank and enough remaining fuel. -/
private theorem grow (k prev v z : Nat) (branches : List (Nat × Priority.Tree))
    (hr : row k v = (prev::branches.map Prod.fst).map (·,ParsedBondKind.single))
    (hz : (molecule k).atomZAt v = z) (bound : rank k v ≤ (molecule k).atomCount)
    (below : ∀ e ∈ branches, rank k v < rank k e.1 ∧ Realizes k v e.1 e.2) :
    Realizes k prev v (.node z (branches.map Prod.snd)) := by
  intro d p room atom par real history
  cases d with
  | zero => omega
  | succ d =>
    rw [read_next,atom,hz]
    have childRow := singles k p _ (atom ▸ hr) real
    rw [par,List.erase_cons_head] at childRow
    rw [childRow,List.map_map,List.map_map]
    congr 1
    apply List.map_congr_left
    intro e he
    obtain ⟨lt,ok⟩ := below e he
    have fresh : e.1 ∉ p.history := fun h => (Nat.not_le_of_gt lt) (history _ h)
    apply ok d _ (by omega) rfl atom (by simp [child,fresh])
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_rfl
    · exact (history _ h).trans lt.le

private theorem rank_bound (k v : Nat) (h : v < (molecule k).atomCount) :
    rank k v ≤ (molecule k).atomCount := by
  unfold rank
  split_ifs <;> simp [atom_count,start,r] at * <;> omega

private theorem carbon_Z (k v : Nat) (h : v < carbonCount k) : (molecule k).atomZAt v = 6 := by
  have hb : carbonCount k ≤ (molecule k).atomCount := by rw [atom_count]; simp [carbonCount,start,r]; omega
  rw [physical_element _ _ (by omega),if_pos h]

private theorem carbon_bound (k v : Nat) (h : v < carbonCount k) : rank k v ≤ (molecule k).atomCount := by
  apply rank_bound
  rw [atom_count]
  simp [carbonCount,start,r] at h
  omega

private theorem leaf (k prev v : Nat) (hr : row k v = [(prev,.single)])
    (lo : carbonCount k ≤ v) (hi : v < (molecule k).atomCount) : Realizes k prev v Priority.h :=
  grow k prev v 1 [] hr (by rw [physical_element _ _ hi,if_neg (by omega)]) (rank_bound k v hi)
    (by simp)

private theorem pair_leaf (k v e : Nat) (lo : start k 0 ≤ v) (hi : v < start k 4) (he : e < 2) :
    rank k v < rank k (firstH k v+e) ∧ Realizes k v (firstH k v+e) Priority.h := by
  have base : v < carbonCount k := by simp [carbonCount]; omega
  have jf : fork k < start k 0 := by simp [fork,start]
  have bound : firstH k v+e < (molecule k).atomCount := by
    rw [atom_count]; simp [firstH,carbonCount,start,r] at *; omega
  constructor
  · unfold rank; split_ifs <;> simp [firstH,carbonCount,start,r,fork] at * <;> omega
  · apply leaf _ _ _ (paired_h_row k v e lo hi he) _ bound
    simp [firstH]; omega

private def endH (k : Nat) := carbonCount k+5+8*r k

set_option maxHeartbeats 1200000 in
private theorem endH_row (k e : Nat) (he : e < 6) : row k (endH k+e) =
    [(if e=0 then start k 4-1 else if e<3 then start k 4+k else start k 4+k+1,.single)] := by
  interval_cases e <;>
    simp (config := {maxSteps := 100000}) (disch := omega) [if_pos,if_neg,List.filterMap_cons,row,
      heavyRow,armSlots,slots,edgeSlot,incident,edge,hydrogenRow,hydrogenBondsAt,headH,tailH,pairRow,endH,
      start,r,carbonCount,TetraStereo.Examples.CumuleneRingFamily.donor,fork,far,Nat.add_assoc]

private theorem endH_leaf (k e : Nat) (h : e < 6) :
    let p := if e=0 then start k 4-1 else if e<3 then start k 4+k else start k 4+k+1
    rank k p < rank k (endH k+e) ∧ Realizes k p (endH k+e) Priority.h := by
  constructor
  · unfold rank; split_ifs <;> simp [endH,carbonCount,start,r,fork] at * <;> omega
  · apply leaf _ _ _ (endH_row k e h) (by simp [endH]; omega)
    rw [atom_count]; simp [endH,carbonCount,start,r]; omega

private def entry (k i j : Nat) := if j=0 then startJunction k i else start k i+j-1
private def site (k i j : Nat) := if j=k+3 then endJunction k i else start k i+j

private theorem spacer (k i j n : Nat) (t : Priority.Tree) (arm : i=2 ∨ i=3)
    (hi : j+n ≤ k+3) (cut : i=3 → j+n ≤ k+2)
    (tail : Realizes k (entry k i (j+n)) (site k i (j+n)) t) :
    Realizes k (entry k i j) (site k i j) (Priority.stem n t) := by
  induction n generalizing j with
  | zero => exact tail
  | succ n ih =>
    let v := start k i+j
    let w := site k i (j+1)
    have idx : j < k+3 := by omega
    have here : site k i j = v := if_neg (by omega)
    have parent : entry k i (j+1) = v := by simp [entry,v]
    have next : (if j=k+2 then endJunction k i else v+1) = w := by
      simp only [w,site,v]; split_ifs <;> omega
    have hc : v < start k 4 := by rcases arm with rfl | rfl <;> simp [v,start,r] <;> omega
    have lo : start k 0 ≤ v := by simp [v,start]; omega
    have within : v < carbonCount k := by simp [carbonCount]; omega
    have lt : rank k v < rank k w := by
      rcases arm with rfl | rfl <;> by_cases h : j+1=k+3 <;>
        simp (disch := omega) [v,w,site,h,rank,endJunction,start,fork,r,if_pos,if_neg] <;> omega
    have adj := stem_row k i j (by omega) idx (by intro a; have := cut a; omega)
    change row k v = pathRow k v (entry k i j) (if j=k+2 then endJunction k i else v+1) at adj
    rw [next] at adj
    have childOK := ih (j+1) (by omega) (by intro e; have := cut e; omega) (by rwa [show (j+1)+n = j+(n+1) by omega])
    rw [parent] at childOK
    rw [here]
    apply grow k _ v 6 [(w,Priority.stem n t),(firstH k v,Priority.h),(firstH k v+1,Priority.h)]
      adj (carbon_Z k v within) (carbon_bound k v within)
    intro e he
    simp at he
    rcases he with rfl | rfl | rfl
    · exact ⟨lt,childOK⟩
    · exact pair_leaf k v 0 lo hc (by decide)
    · exact pair_leaf k v 1 lo hc (by decide)

private theorem tip (k : Nat) :
    let v := start k 4-1
    Realizes k (v-1) v Priority.methyl := by
  let v := start k 4-1
  have lo : start k 0 ≤ v := by simp [v,start,r]; omega
  have hi : v < start k 4 := by simp [v,start,r]
  have hc : v < carbonCount k := by simp [v,carbonCount,start,r]; omega
  apply grow k (v-1) v 6 [(firstH k v,Priority.h),(firstH k v+1,Priority.h),(endH k,Priority.h)]
    (alkyl_tip_row k) (carbon_Z k _ hc) (carbon_bound k _ hc)
  intro e he
  simp at he
  rcases he with rfl | rfl | rfl
  · exact pair_leaf k v 0 lo hi (by decide)
  · exact pair_leaf k v 1 lo hi (by decide)
  · simpa [v] using endH_leaf k 0 (by decide)

private def bareParent (k j : Nat) := if j=0 then fork k else start k 4+j-1

private theorem ethyl (k : Nat) : Realizes k (bareParent k k) (start k 4+k) (Priority.branch 0) := by
  let v := start k 4+k
  have hc : v+1 < carbonCount k := by simp [v,carbonCount]
  have m : Realizes k v (v+1) Priority.methyl := by
    apply grow k v (v+1) 6 [(endH k+3,Priority.h),(endH k+4,Priority.h),(endH k+5,Priority.h)]
      (ethyl_row k).2 (carbon_Z k _ hc) (carbon_bound k _ hc)
    intro e he
    simp at he
    rcases he with rfl | rfl | rfl
    · simpa [v] using endH_leaf k 3 (by decide)
    · simpa [v] using endH_leaf k 4 (by decide)
    · simpa [v] using endH_leaf k 5 (by decide)
  apply grow k _ v 6 [(v+1,Priority.methyl),(endH k+1,Priority.h),(endH k+2,Priority.h)]
    (ethyl_row k).1 (carbon_Z k _ (by omega)) (carbon_bound k _ (by omega))
  intro e he
  simp at he
  rcases he with rfl | rfl | rfl
  · refine ⟨?_,m⟩
    simp (disch := omega) [rank,v,start,r,fork,if_neg,if_pos]
  · simpa [v] using endH_leaf k 1 (by decide)
  · simpa [v] using endH_leaf k 2 (by decide)

private theorem bare (k j n : Nat) (len : j+n=k) :
    Realizes k (bareParent k j) (start k 4+j) (Priority.branch n) := by
  induction n generalizing j with
  | zero => simpa [show j=k by omega] using ethyl k
  | succ n ih =>
    let v := start k 4+j
    have hc : v < carbonCount k := by simp [v,carbonCount]; omega
    apply grow k _ v 6 [(v+1,Priority.branch n)] (branch_row k j (by omega))
      (carbon_Z k v hc) (carbon_bound k v hc)
    intro e he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨?_,?_⟩
    · simp (disch := omega) [v,rank,start,r,fork,if_neg,if_pos]
    · simpa [v,bareParent,Nat.add_assoc] using ih (j+1) (by omega)

private theorem pendant_valid (k : Nat) :
    Realizes k (shared k) (start k 2) (Priority.pendant k) := by
  have end3 : Realizes k (entry k 3 (0+(k+2))) (site k 3 (0+(k+2))) Priority.methyl := by
    convert tip k using 1 <;> simp [entry,site,start,r] <;> omega
  have alkyl := spacer k 3 0 (k+2) _ (Or.inr rfl) (by omega) (by omega) end3
  have low : fork k < carbonCount k := by simp [fork,carbonCount,start,r]; omega
  have arms : Realizes k (start k 3-1) (fork k) (Priority.c [Priority.stem (k+2) Priority.methyl,Priority.branch k]) := by
    apply grow k _ _ 6 [(start k 3,Priority.stem (k+2) Priority.methyl),(start k 4,Priority.branch k)]
      (fork_row k) (carbon_Z _ _ low) (carbon_bound _ _ low)
    intro e he
    simp at he
    rcases he with rfl | rfl
    · refine ⟨?_,?_⟩
      · simp (disch := omega) [rank,start,r,fork,if_neg]
      · simpa [entry,site,startJunction] using alkyl
    · refine ⟨?_,?_⟩
      · simp (disch := omega) [rank,start,r,fork,if_neg]
      · simpa [bareParent] using bare k 0 k (by omega)
  have end2 : Realizes k (entry k 2 (0+(k+3))) (site k 2 (0+(k+3)))
      (Priority.c [Priority.stem (k+2) Priority.methyl,Priority.branch k]) := by
    convert arms using 1 <;> (simp [entry,site,endJunction,start,r]; try omega)
  simpa [entry,site,startJunction,Priority.pendant] using
    spacer k 2 0 (k+3) _ (Or.inl rfl) (by omega) (by omega) end2

end TetraStereo.Examples.CumuleneRingFamily.RawTrees
