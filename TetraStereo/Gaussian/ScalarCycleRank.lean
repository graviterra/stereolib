import TetraStereo.Gaussian.ScalarCycleFrame

/-!
# Graviterra — the exact rank of the common diagonal

Every arithmetic relation stable under partial coordinate selections
splits into equally ranked components. The diagonal is the image of
the broadcast of any one component.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable
section
variable {S : Hat.System} {J : Type} [Fintype J] {P : Set (J → Space S)}
  {X : Space S →+ Space S}

theorem injection (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hp : (ambient S).alg.has P) (h : ∀ v ∈ P, X ∘ v = 0 → v = 0) :
    rank P = rank (act X J '' P) := by
  have e : part (act X J) P = {0} := by
    ext v
    exact ⟨fun hv => h _ hv.1 hv.2,fun hv => (show v = 0 from hv).symm ▸
      (show (0 : J → Space S) ∈ part _ P from ⟨(ambient S).zero hp,(act X J).map_zero⟩)⟩
  have eq := nullity (ranks S) (act_has (J := J) hx) hp
  rw [e,(ranks S).empty,add_zero] at eq
  exact eq
end

variable {I J : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype J]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}
  {P : Set (J → V I u hu)} (hp : (ambient (model I u hu)).alg.has P)
  (h : ∀ e : Selector I, ∀ v ∈ P, frame u hu e ∘ v ∈ P) (j : I)

def piece (P : Set (J → V I u hu)) (s : Finset I) := act (mask u hu s) J '' P
def diagonal (P : Set (J → V I u hu)) (i : I) := act (broadcast u hu i) J '' P

omit [Fintype J] in
theorem push_mask {s : Finset I} {i : I} :
    act (mask u hu s) J '' piece P (insert i s) = piece P s := by
  unfold piece
  rw [image_image]
  have e : act (mask u hu s) J ∘ act (mask u hu (insert i s)) J = act (mask u hu s) J :=
    funext fun _ => funext fun _ => inside u hu _ (Finset.subset_insert _ _)
  exact congrArg (fun g => g '' P) e
include h in
omit [Fintype J] in
theorem push_broadcast {s : Finset I} {i : I} (hi : i ∉ s) :
    act (broadcast u hu i) J '' part (act (mask u hu s) J) (piece P (insert i s)) =
      diagonal P j := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨⟨x,hx,rfl⟩,_⟩,rfl⟩
    have hm : act (mask u hu (insert i s)) J x ∈ P := h _ _ hx
    refine ⟨_,h (fun _ => some i) _ hm,?_⟩
    exact funext fun _ => broadcast_twice u hu _ _ _
  rintro _ ⟨v,hv,rfl⟩
  let y := act (broadcast u hu j) J v
  have hy : y ∈ P := h (fun _ => some j) v hv
  let z := act (mask u hu {i}) J y
  have hz : z ∈ P := h _ y hy
  have hm : z ∈ piece P (insert i s) := by
    refine ⟨z,hz,?_⟩
    funext k
    have he : broadcast u hu i (y k) = y k := broadcast_twice u hu _ _ _
    change mask u hu (insert i s) (mask u hu {i} (y k)) = mask u hu {i} (y k)
    rw [split_insert u hu _ hi,disjoint u hu _ hi,zero_add,
      at_mask u hu _ (Finset.mem_singleton_self i),he]
  refine ⟨z,⟨hm,funext fun _ => disjoint u hu _ hi⟩,?_⟩
  funext k
  exact (at_mask u hu (y k) (Finset.mem_singleton_self i)).trans (broadcast_twice u hu _ _ _)

omit [Fintype J] in
theorem reconstruct {s : Finset I} {i : I} (hi : i ∉ s) {v : J → V I u hu}
    (hv : v ∈ part (act (mask u hu s) J) (piece P (insert i s)))
    (h0 : broadcast u hu i ∘ v = 0) : v = 0 := by
  obtain ⟨⟨x,hx,rfl⟩,e⟩ := hv
  funext k
  have a : mask u hu s (x k) = 0 :=
    (inside u hu (x k) (Finset.subset_insert i s)).symm.trans (congrFun e k)
  have b : broadcast u hu i (x k) = 0 :=
    (at_mask u hu (x k) (Finset.mem_insert_self i s)).symm.trans (congrFun h0 k)
  change mask u hu (insert i s) (x k) = 0
  rw [split_insert u hu _ hi,a,b,(mask u hu {i}).map_zero,add_zero]

include hp h
theorem pieces (s : Finset I) : rank (piece P s) = s.card * rank (diagonal P j) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : piece P ∅ = {0} := by
      apply Subset.antisymm
      · rintro _ ⟨x,_,rfl⟩
        exact funext fun _ => empty u hu _
      exact singleton_subset_iff.mpr ⟨0,(ambient _).zero hp,(ScalarTable.act (mask u hu (∅ : Finset I)) J).map_zero⟩
    rw [e,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact (ranks _).empty
  | @insert i s hi ih =>
    have hn : (ambient (model I u hu)).alg.has (piece P (insert i s)) :=
      image_has (act_has (mask_graph u hu _)) hp
    have hm := act_has (J := J) (mask_graph u hu s)
    have r := nullity (ranks _) hm hn
    have q := injection (broadcast_graph u hu i) (part_has hm hn)
      (fun _ hv => reconstruct hi hv)
    rw [push_broadcast h j hi] at q
    rw [push_mask] at r
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← ih,← q]
    exact r

theorem diagonal_rank : Fintype.card I * rank (diagonal P j) = rank P := by
  have e : piece P Finset.univ = P := by
    have he : ⇑(act (mask u hu (Finset.univ : Finset I)) J) = id := funext fun _ => funext fun _ => full u hu _
    rw [piece,he,image_id]
  simpa only [e,Finset.card_univ] using (pieces hp h j Finset.univ).symm

#print axioms injection
#print axioms push_broadcast
#print axioms reconstruct
#print axioms pieces
#print axioms diagonal_rank

end Graviterra.Gaussian.Cycle
end
