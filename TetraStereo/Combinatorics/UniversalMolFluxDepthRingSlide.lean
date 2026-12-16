import TetraStereo.Combinatorics.UniversalMolFluxDepthRingExchange

/-!
# Exact reduction from cyclic exchanges to slides along the free path

Orient the two exchanged positions by which one initially carries the
interior sign. The occupied set then loses that position and gains its
vacant neighbour. Conversely this set update forces precisely the two
specified changes of sign in the full word.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip
variable {n : ℕ} {x y : Record n}

private theorem update (same : x.1 = y.1) {a b : Fin (width n)}
    (ha : edge x a.val = x.1) (hb : edge x b.val ≠ x.1)
    (ab : edge y a.val = edge x b.val) (ba : edge y b.val = edge x a.val)
    (fixed : ∀ i : Fin (width n), i ≠ a → i ≠ b → edge y i.val = edge x i.val) :
    a ∈ x.2.val ∧ b ∉ x.2.val ∧ y.2.val = insert b (x.2.val.erase a) := by
  have ma := (edge_mem x a).mp ha
  have mb := mt (edge_mem x b).mpr hb
  refine ⟨ma,mb,?_⟩
  ext i
  rw [Finset.mem_insert,Finset.mem_erase,← edge_mem y,← edge_mem x,← same]
  by_cases ib : i = b
  · subst i
    simp [ba,ha]
  by_cases ia : i = a
  · subst i
    simp [ab,hb,ib]
  simp [fixed i ia ib,ia,ib]

private theorem slide_turn (hn : 3 ≤ n) (same : x.1 = y.1) {a b : Fin (width n)}
    (one : Nat.dist a.val b.val = 1) (ma : a ∈ x.2.val) (mb : b ∉ x.2.val)
    (e : y.2.val = insert b (x.2.val.erase a)) : Turn x y := by
  have hwidth : width n ≤ 4*n+2 := by unfold width; omega
  have ne : a ≠ b := fun e => mb (e ▸ ma)
  refine ⟨a.val,b.val,lt_of_lt_of_le a.isLt hwidth,lt_of_lt_of_le b.isLt hwidth,
    Or.inl one,?_,?_,?_,?_⟩
  · simp [edge_read,ma,mb]
  · simp [edge_read,e,ne,mb,same]
  · simp [edge_read,e,ma,same]
  intro i _ ia ib
  by_cases inside : i < width n
  · let j : Fin (width n) := ⟨i,inside⟩
    have ja : j ≠ a := fun h => ia (congrArg Fin.val h)
    have jb : j ≠ b := fun h => ib (congrArg Fin.val h)
    change edge y j.val = edge x j.val
    simp [edge_read,e,ja,jb,same]
  rw [edge_forced y (le_of_not_gt inside),edge_forced x (le_of_not_gt inside),same]

theorem turn_iff (x y : Record n) (hn : 3 ≤ n) :
    Turn x y ↔ x.1 = y.1 ∧ ∃ a b : Fin (width n), Nat.dist a.val b.val = 1 ∧
      a ∈ x.2.val ∧ b ∉ x.2.val ∧ y.2.val = insert b (x.2.val.erase a) := by
  constructor
  · intro h
    have same := direction hn h
    obtain ⟨a,b,one,ne,ab,ba,fixed⟩ := internal hn h
    refine ⟨same,?_⟩
    by_cases ha : edge x a.val = x.1
    · have hb : edge x b.val ≠ x.1 := fun e => ne (ha.trans e.symm)
      exact ⟨a,b,one,update same ha hb ab ba fixed⟩
    have hb : edge x b.val = x.1 := by
      revert ha ne
      cases edge x a.val <;> cases edge x b.val <;> cases x.1 <;> simp
    exact ⟨b,a,(Nat.dist_comm ..).trans one,
      update same hb ha ba ab (fun i ib ia => fixed i ia ib)⟩
  rintro ⟨same,a,b,one,ma,mb,e⟩
  exact slide_turn hn same one ma mb e

assert_kernel_only turn_iff

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip
