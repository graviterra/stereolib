import TetraStereo.Combinatorics.UniversalMolFluxDepthRingToken

/-!
# Sorted indices describe exactly the token graph of a path

The set of occupied slots recovers all ranks by sorting. A legal slide
into a vacant adjacent slot preserves every other rank. Thus the sorted
representation adds no labels and removes no legal edges. Both the
vertex equivalence and the edge criterion allow arbitrary N and k.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Token

variable {N k : ℕ} (x y : State N k)

/-- Forget the sorted indices. -/
def toSet : Finset (Fin N) := Finset.univ.image x.mark

theorem mem_toSet (a : Fin N) : a ∈ toSet x ↔ ∃ i, x.mark i = a := by
  simp [toSet]

theorem mark_mem (i : Fin k) : x.mark i ∈ toSet x :=
  (mem_toSet x _).mpr ⟨i,rfl⟩

theorem card_toSet : (toSet x).card = k := by
  rw [toSet,Finset.card_image_of_injective _ x.strict.injective,Finset.card_univ,Fintype.card_fin]

theorem mark_sorted : x.mark = (toSet x).orderEmbOfFin (card_toSet x) :=
  Finset.orderEmbOfFin_unique _ (mark_mem x) x.strict

def setEquiv (N k : ℕ) : State N k ≃ {s : Finset (Fin N) // s.card = k} where
  toFun z := ⟨toSet z,card_toSet z⟩
  invFun s := ⟨s.1.orderEmbOfFin s.2,(s.1.orderEmbOfFin s.2).strictMono⟩
  left_inv z := State.ext (mark_sorted z).symm
  right_inv s := Subtype.ext (Finset.image_orderEmbOfFin_univ s.1 s.2)

@[simp] theorem toSet_inv (s : {s : Finset (Fin N) // s.card = k}) :
    toSet ((setEquiv N k).symm s) = s.1 :=
  congrArg Subtype.val ((setEquiv N k).apply_symm_apply s)

private theorem vacant (i : Fin k) (one : Nat.dist (x.mark i).val (y.mark i).val = 1)
    (rest : ∀ j, j ≠ i → x.mark j = y.mark j) : y.mark i ∉ toSet x := by
  intro h
  obtain ⟨j,eq⟩ := (mem_toSet x _).mp h
  by_cases same : j = i
  · subst j
    rw [eq,Nat.dist_self] at one
    contradiction
  exact same (y.strict.injective ((rest j same).symm.trans eq))

private theorem slide (i : Fin k) (rest : ∀ j, j ≠ i → x.mark j = y.mark j) :
    toSet y = insert (y.mark i) ((toSet x).erase (x.mark i)) := by
  ext a
  rw [Finset.mem_insert, Finset.mem_erase, mem_toSet, mem_toSet]
  constructor
  · rintro ⟨j,rfl⟩
    by_cases same : j = i
    · exact .inl (congrArg y.mark same)
    rw [← rest j same]
    exact .inr ⟨x.strict.injective.ne same,j,rfl⟩
  · rintro (rfl | ⟨ne,j,rfl⟩)
    · exact ⟨i,rfl⟩
    exact ⟨j,(rest j (fun e => ne (congrArg x.mark e))).symm⟩

private theorem strict_update (i : Fin k) (b : Fin N)
    (one : Nat.dist (x.mark i).val b.val = 1) (free : b ∉ toSet x) :
    StrictMono (Function.update x.mark i b) := by
  have away (j : Fin k) : x.mark j ≠ b :=
    fun eq => free ((mem_toSet x _).mpr ⟨j,eq⟩)
  unfold Nat.dist at one
  intro l r lt
  by_cases left : l = i
  · subst l
    rw [Function.update_self,Function.update_of_ne lt.ne']
    have := x.strict lt
    have := away r
    omega
  by_cases right : r = i
  · subst r
    rw [Function.update_self,Function.update_of_ne left]
    have := x.strict lt
    have := away l
    omega
  rw [Function.update_of_ne left,Function.update_of_ne right]
  exact x.strict lt

/-- An edge exchanges an occupied slot and a vacant neighbour. -/
theorem step_iff : Step x y ↔ ∃ a b : Fin N, Nat.dist a.val b.val = 1 ∧
    a ∈ toSet x ∧ b ∉ toSet x ∧ toSet y = insert b ((toSet x).erase a) := by
  constructor
  · rintro ⟨i,one,rest⟩
    exact ⟨_,_,one,mark_mem x i,vacant x y i one rest,slide x y i rest⟩
  · rintro ⟨a,b,one,occ,free,eq⟩
    obtain ⟨i,rfl⟩ := (mem_toSet x _).mp occ
    have mem (j : Fin k) : Function.update x.mark i b j ∈ toSet y := by
      rw [eq, Finset.mem_insert, Finset.mem_erase]
      by_cases same : j = i
      · subst j
        exact .inl (Function.update_self ..)
      rw [Function.update_of_ne same]
      exact .inr ⟨x.strict.injective.ne same,mark_mem x j⟩
    have update : Function.update x.mark i b = y.mark :=
      (Finset.orderEmbOfFin_unique (card_toSet y) mem (strict_update x i b one free)).trans
        (mark_sorted y).symm
    refine ⟨i,?_,fun j hj => ?_⟩
    · rw [← update,Function.update_self]
      exact one
    rw [← update,Function.update_of_ne hj]

assert_kernel_only mem_toSet
assert_kernel_only mark_mem
assert_kernel_only card_toSet
assert_kernel_only mark_sorted
assert_kernel_only setEquiv
assert_kernel_only toSet_inv
assert_kernel_only step_iff

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Token
