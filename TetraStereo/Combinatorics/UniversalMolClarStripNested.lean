import TetraStereo.Combinatorics.UniversalMolClarStripCore

/-! # Changes touching the interior of another one

Every changed right site of a touching orbit lies strictly
inside. The orbits are disjoint. If they use all the available
interior sites at three sites each, they are individual cells.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I K : Type*} {E : I → I → Prop} {P : Perm I} {q : K → Perm I}
  {a : Chart E} {B : Finset Point} {S : K → Finset (Face B)}

structure Family (a : Chart E) (P : Perm I) (q : K → Perm I)
    (S : K → Finset (Face B)) : Prop where
  sw : Switches E P q
  reg : ∀ i, Region a P (q i) (S i)

theorem stable_mark (a : Chart E) (U : Finset (Face B)) :
    Stable (net a B) (mark U) U := by
  intro e h
  unfold mark at h
  split_ifs at h <;> grind

variable (W : Family a P q S)
include W

theorem Family.diff (i) (e) :
    drop (net a B) (mark (S i)) e = price P e - price (q i) e := (W.reg i).inc e

theorem Family.changes :
    Changes (net a B) (price P) (fun i => mark (S i)) := by
  refine ⟨fun i => if_neg (W.reg i).out,?_,?_,?_⟩
  · intro i
    obtain ⟨f,hf⟩ := (W.reg i).nonempty
    exact ⟨f,by simp [mark,hf]⟩
  · intro i j ne e d
    have h := changed e (sub_ne_zero.mp ((W.diff i e).symm.trans_ne (sub_ne_zero.mpr d)))
    have u := W.sw.sep i j ne (R e) h
    exact sub_eq_zero.mp ((W.diff j e).trans (by simp [price,u]))
  · intro i e lt
    have n : 0 < price P e - price (q i) e :=
      (W.diff i e) ▸ (show 0 < drop (net a B) (mark (S i)) e from sub_pos.mpr lt)
    exact if_pos (forces (show 0 < price P e by have := nonneg (q i) e;omega))

variable [Fintype I] {i j : K}

theorem Family.all_inside (G : Solid a B) (ne : j ≠ i)
    (touch : Touch (net a B) (mark (S j)) (S i)) :
    moved P (q j) ⊆ core a (S i) := by
  let D := net a B
  let T (r : I) := Local a (S i) r
  have inside (e : Edge E) (m : Moves P (q j) (R e)) (h : Touching D (S i) e) :
      T (R e) := by
    rcases mem_union.mp ((W.reg i).right G h) with k|k
    · exact (((mem_moved _).mp k) (W.sw.sep _ _ ne _ m)).elim
    · exact (mem_core _).mp k
  obtain ⟨e,v,h⟩ := touch
  have start : Moves P (q j) (R e) :=
    changed e (sub_ne_zero.mp ((W.diff j e).symm.trans_ne (sub_ne_zero.mpr h)))
  have same (r) (hr : Moves P (q j) r) :
      T (step P (q j) r) ↔ T r := by
    let b := chosen W.sw.base (step P (q j) r)
    let d := chosen (W.sw.alt j) r
    have z : L b = L d := follow P (q j) r
    exact ⟨fun h => inside d hr (pair_second (e := b) (pair_local b h) (.inr z)),
      fun h => inside b ((step_moves ..).mpr hr)
        (pair_second (e := d) (pair_local d h) (.inr z.symm))⟩
  intro r hr
  exact (mem_core r).mpr (((W.reg j).one.sync T same _ _ start ((mem_moved r).mp hr)).mp
    (inside e start v))

theorem Family.many (G : Solid a B) (ne : j ≠ i)
    (touch : Touch (net a B) (mark (S j)) (S i)) :
    3 ≤ (moved P (q j)).card :=
  (three_changes G W.sw W.diff (W.reg i).out (stable_mark a _) ne touch).trans
    (card_le_card (fun _ h => (mem_moved _).mpr (mem_filter.mp h).2.1))

variable [Fintype K]

omit W [Fintype I] in
def children (a : Chart E) (S : K → Finset (Face B)) (i : K) :=
  (univ.erase i).filter fun j => Touch (net a B) (mark (S j)) (S i)

omit W [Fintype I] in
@[simp] theorem child : j ∈ children a S i ↔ j ≠ i ∧ Touch (net a B) (mark (S j)) (S i) :=
  by simp [children]

theorem Family.tally (G : Solid a B) (i : K) :
    3 * (children a S i).card ≤ (core a (S i)).card ∧
    ((core a (S i)).card = 3 * (children a S i).card →
      ((∀ j ∈ children a S i, ∃ p : B, S j = {some p} ∧
        (moved P (q j)).image a.R = {p.val,east p,north p}) ∧
       (∀ r ∈ core a (S i), ∃ j ∈ children a S i, r ∈ moved P (q j)))) := by
  let C := children a S i
  let T (j) := moved P (q j)
  have dis : Set.PairwiseDisjoint (↑C) T := by
    intro j _ k _ ne
    exact disjoint_left.mpr fun r hj hk =>
      ((mem_moved _).mp hk) (W.sw.sep _ _ ne r ((mem_moved _).mp hj))
  have sub : C.biUnion T ⊆ core a (S i) := by
    intro r hr
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hr
    exact W.all_inside G (child.mp hj).1 (child.mp hj).2 h
  have ge (j) (hj : j ∈ C) : 3 ≤ (T j).card := W.many G (child.mp hj).1 (child.mp hj).2
  have low : 3 * C.card ≤ (C.biUnion T).card := by
    rw [card_biUnion dis]
    simpa [Nat.mul_comm] using sum_le_sum ge
  refine ⟨low.trans (card_le_card sub),fun h => ?_⟩
  have eq : C.biUnion T = core a (S i) := eq_of_subset_of_card_le sub (h.trans_le low)
  refine ⟨?_,fun r hr => mem_biUnion.mp (eq.symm ▸ hr)⟩
  intro j hj
  apply (W.reg j).short G
  apply Nat.le_antisymm _ (ge j hj)
  by_contra! lt
  have strict := sum_lt_sum ge ⟨j,hj,lt⟩
  rw [← card_biUnion dis,eq,h] at strict
  simp [C,Nat.mul_comm] at strict

assert_kernel_only Family.changes
assert_kernel_only Family.tally
end
end TetraStereo.Clar.Hex.Strip
