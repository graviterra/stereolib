import CappedBondInventory

/-! The molecular graph of every single-arm methyl-capped dication opening. -/
namespace CappedDicationGraph
open TetraStereo.OneCenter RawMolecule PartnerRingTopology PartnerDepth.Molecules
open PartnerHydrogenInventory RawRingClosure CappedBondInventory
open private single keep split_bond size_core from CappedBondInventory
open private good from PartnerForkLabels

def cutAtom (n : Nat) (right : Bool) (j : Fin (n+3)) := start n (!right)+j.val
def opened (n : Nat) (high right : Bool) (j : Fin (n+3)) :=
  let a := cutAtom n right j
  RingOpeningDonor.cutAndCap (skeleton n true high) a (a+1)

private theorem old_admit (n : Nat) (high : Bool) : (skeleton n true high).Admissible :=
  ⟨good n true high,PartnerRootTotal.skeleton_unique ..⟩

private theorem segment_mem (n : Nat) (r : Bool) :
    (⟨0,start n r,n+3,some 2⟩ : Segment) ∈ segments n := by cases r <;> simp [segments,start]

private theorem records (n : Nat) (high r : Bool) {a b}
    (pos : (a = 0 ∧ b = start n r) ∨ (start n r ≤ a ∧ a < start n r+(n+3) ∧ b = a+1) ∨
      (a = start n r+(n+3) ∧ 2 = b)) : single a b ∈ (skeleton n true high).bonds := by
  rw [heavy_bonds]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨_,segment_mem n r,(in_segment ..).mpr ⟨rfl,?_⟩⟩
  simpa using pos

theorem cut_present (n : Nat) (high right : Bool) (j : Fin (n+3)) :
    single (cutAtom n right j) (cutAtom n right j+1) ∈ (skeleton n true high).bonds :=
  records n high (!right) (Or.inr (Or.inl ⟨by simp [cutAtom],by dsimp [cutAtom]; omega,rfl⟩))

/-- Atom and edge counts of the actual expanded control, independently of the cut. -/
theorem sizes (n : Nat) (high right : Bool) (j : Fin (n+3)) :
    (opened n high right j).atomCount = 24*n+93 ∧ (opened n high right j).bonds.length = 24*n+92 := by
  let m := skeleton n true high
  let a := cutAtom n right j
  have edge := cut_present n high right j
  have ad := old_admit n high
  have raw := heavy_counts n true high
  have total : (schedule m).sum = 16*n+50 := hydrogen_total ..
  have schedule' := schedule_core ad edge
  have lenOld := (split_bond ad.2 edge).length_eq
  have h := (bonds ad edge).length_eq
  have length_alloc := congrArg List.length (allocated_targets (schedule m) 0 (m.atomCount+2))
  simp only [List.length_map,List.length_range'] at length_alloc
  change m.bonds.length = (m.bonds.filter (keep a (a+1))).length+1 at lenOld
  change (opened n high right j).bonds.length = _ at h
  change m.atomCount = _ ∧ m.bonds.length = _ at raw
  change (schedule (core m a (a+1))) = schedule m ++ [3,3] at schedule'
  change List.length _ = (((core m a (a+1)).bonds ++ allocated 0 (m.atomCount+2) (schedule m)) ++ _ ++ _).length at h
  simp only [core,List.length_append,List.length_cons,List.length_nil,batch,List.length_map,List.length_range] at h
  constructor
  · change (core m a (a+1)).withExplicitHydrogens.atomCount = _
    rw [RawExpandedIntakeConstruction.withExplicitHydrogens_atomCount_eq_sum]
    change (core m a (a+1)).atomCount + (schedule (core m a (a+1))).sum = _
    rw [size_core,schedule',List.sum_append,total,raw.1]
    simp; omega
  · change (RingOpeningDonor.cutAndCap m a (a+1)).bonds.length = _
    change (RingOpeningDonor.cutAndCap m a (a+1)).bonds.length = _ at h
    omega

private theorem cap_reach {m : RawMolecule} {a b x y} (edge : single x y ∈ m.bonds)
    (ok : keep a b (single x y) = true) : Linked (core m a b) x y :=
  ⟨single x y,List.mem_append_left _ (List.mem_filter.mpr ⟨edge,ok⟩),by simp [RawBond.connects]⟩

private theorem endpoints_reached (n : Nat) (high right : Bool) (j : Fin (n+3)) :
    let m := skeleton n true high
    let a := cutAtom n right j
    Reach (core m a (a+1)) a ∧ Reach (core m a (a+1)) (a+1) := by
  intro m a
  let c := core m a (a+1)
  have pos (r) : 5 ≤ start n r := by cases r <;> simp [start]
  have large : 5 ≤ a := by dsimp [a,cutAtom]; have := pos (!right); omega
  have head (r) : Reach c (start n r) := Relation.ReflTransGen.refl.tail (cap_reach
    (records n high r (Or.inl ⟨rfl,rfl⟩)) (by simp [keep,show 0 ≠ a by omega]))
  have middle (r) (i : Nat) (hi : i < n+3) (off : start n r+i ≠ a) :
      Linked c (start n r+i) (start n r+i+1) := cap_reach
    (records n high r (Or.inr (Or.inl ⟨by omega,by omega,rfl⟩))) (by simp [keep,off]; omega)
  have run (r) (i : Nat) (bound : i ≤ n+3)
      (off : ∀ l < i, start n r+l ≠ a) : Reach c (start n r+i) := by
    induction i with
    | zero => exact head r
    | succ i ih => exact (ih (by omega) (fun _ h => off _ (by omega))).tail (middle r i (by omega) (off i (by omega)))
  have last (r) : Linked c (start n r+(n+3)) 2 := cap_reach
    (records n high r (Or.inr (Or.inr ⟨rfl,rfl⟩))) (by simp [keep,show 2 ≠ a by omega,show a ≠ 1 by omega])
  have donor := (run right (n+3) le_rfl (by
    intro l hl
    cases right <;> simp [a,cutAtom,start] <;> omega)).tail (last right)
  have backwards (i : Nat) (bound : i ≤ n+3) (past : j.val < n+3-i) :
      Reach c (start n (!right)+(n+3-i)) := by
    induction i with
    | zero => exact donor.tail (linked_comm (last (!right)))
    | succ i ih =>
      have prev := ih (by omega) (by omega)
      let l := n+3-(i+1)
      have step := middle (!right) l (by dsimp [l]; omega) (by dsimp [l,a,cutAtom]; omega)
      have eq : start n (!right)+(n+3-i) = start n (!right)+l+1 := by dsimp [l]; omega
      rw [eq] at prev
      exact prev.tail (linked_comm step)
  refine ⟨run (!right) j.val (by omega) (by intro l hl; dsimp [a,cutAtom]; omega),?_⟩
  have back := backwards (n+3-(j.val+1)) (by omega) (by omega)
  convert back using 1
  dsimp [a,cutAtom]
  omega

theorem core_connected (n : Nat) (high right : Bool) (j : Fin (n+3)) :
    let m := skeleton n true high
    let a := cutAtom n right j
    let c := core m a (a+1)
    ∀ v < c.atomCount, Reach c v := by
  intro m a c
  have ⟨l,r⟩ := endpoints_reached n high right j
  change Reach c a at l
  change Reach c (a+1) at r
  have old {v : Nat} (walk : Reach m v) : Reach c v := by
    induction walk with
    | refl => exact .refl
    | @tail u v _ link ih =>
      obtain ⟨e,mem,joins⟩ := link
      by_cases cut : keep a (a+1) e = true
      · exact ih.tail ⟨e,List.mem_append_left _ (List.mem_filter.mpr ⟨mem,cut⟩),joins⟩
      · simp [keep,RawBond.connects] at cut joins
        have lands : v = a ∨ v = a+1 := by grind
        rcases lands with rfl|rfl
        · exact l
        · exact r
  intro v hv
  by_cases hv' : v < m.atomCount
  · exact old (heavy_connected n true high v hv')
  · change v < (core m a (a+1)).atomCount at hv
    rw [size_core] at hv
    have caps : v = m.atomCount ∨ v = m.atomCount+1 := by omega
    rcases caps with rfl|rfl
    · exact l.tail ⟨single a m.atomCount,List.mem_append_right _ (List.mem_cons_self),by simp [RawBond.connects]⟩
    · exact r.tail ⟨single (a+1) (m.atomCount+1),List.mem_append_right _ (by simp),by simp [RawBond.connects]⟩

theorem connected (n : Nat) (high right : Bool) (j : Fin (n+3)) (v : Nat)
    (inside : v < (opened n high right j).atomCount) : Reach (opened n high right j) v := by
  let c := core (skeleton n true high) (cutAtom n right j) (cutAtom n right j+1)
  have old {u} (hu : u < c.atomCount) : Reach c.withExplicitHydrogens u := by
    have walk := core_connected n high right j u hu
    apply Relation.ReflTransGen.mono ?_ walk
    rintro p q ⟨e,he,joins⟩
    exact ⟨e,c.withExplicitHydrogens_oldBond_mem e he,joins⟩
  by_cases hv : v < c.atomCount
  · exact old hv
  · obtain ⟨p,hp,edge⟩ := RawExpandedIntakeConstruction.fresh_atom_has_generated_single_bond c v (by omega) inside
    exact (old hp).tail ⟨_,edge,by simp [RawBond.connects]⟩

end CappedDicationGraph
assert_kernel_only CappedDicationGraph.sizes
assert_kernel_only CappedDicationGraph.connected
