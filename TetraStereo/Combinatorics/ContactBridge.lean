import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import TetraStereo.KernelOnly

/-! # Lifting triple relations across one possibly disconnected fibre

Use a section to identify the ambient group with Q × J. The zero
fibre is X, the fibres indexed by M are Y, and each new label in B
is inserted on the section. A half-set in Q meets the enlarged set
after any translation. The omission budget then gives a common point
after a single move in X. This connects the exceptional fibre to a
fibre on which the normalized function already vanishes.
-/

namespace TetraStereo.Combinatorics.ContactBridge

open Finset

variable {Q J H : Type*} [AddCommGroup Q] [AddCommGroup J] [AddCommGroup H]

def Triples {G : Type*} [Add G] (T : Set G) (g : G → H) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T → g (a+b) = g a + g b

def Linked (X A : Finset J) : Prop :=
  ∀ v ∈ A, Relation.ReflTransGen
    (fun a b => a ∈ A ∧ b ∈ A ∧ ∃ x ∈ X, b = a + x) 0 v

def occupied (M B : Finset Q) (X : Finset J) (Y : Q → Finset J) : Set (Q × J) :=
  {a | (a.1 = 0 ∧ a.2 ∈ X) ∨ (a.1 ∈ M ∧ a.2 ∈ Y a.1) ∨ (a.1 ∈ B ∧ a.2 = 0)}

def base (M B : Finset Q) : Set Q := {i | i = 0 ∨ i ∈ M ∨ i ∈ B}

variable [Fintype Q] [Fintype J]
  {M B : Finset Q} {X : Finset J} {Y : Q → Finset J}

def holes (A : Finset J) := Fintype.card J - A.card

/-- Assumptions on the quotient after selecting a linear section. -/
structure Layout (M B : Finset Q) (X : Finset J) (Y : Q → Finset J) : Prop where
  binary : ∀ i : Q, i + i = 0
  half : 2 * M.card = Fintype.card Q
  old : (0 : Q) ∉ M
  fresh : (0 : Q) ∉ B
  disjoint : Disjoint M B
  extra : B.Nonempty
  origin : (0 : J) ∈ X
  section_mem : ∀ i ∈ M, (0 : J) ∈ Y i
  budget : (∑ i ∈ M, holes (Y i)) < X.card
  connected : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Linked X (Y i) ∨ Linked X (Y j)

/-- The translate of M has half the group, and M ∪ B has strictly
more than half. Hence every i has a distinct partner in M. -/
theorem partner (L : Layout M B X Y) (i : Q) :
    ∃ j ∈ M, i ≠ j ∧ (i + j ∈ M ∨ i + j ∈ B) := by
  classical
  let T := M.image (fun j => i + j)
  have size : T.card = M.card := card_image_of_injective M (fun _ _ h => add_left_cancel h)
  have meet : ¬ Disjoint T (M ∪ B) := by
    intro h
    have le := card_le_univ (T ∪ (M ∪ B))
    rw [card_union_of_disjoint h,card_union_of_disjoint L.disjoint,size] at le
    have := card_pos.mpr L.extra
    have := L.half
    omega
  obtain ⟨z,hz,h⟩ := not_disjoint_iff.mp meet
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  refine ⟨j,hj,fun eq => ?_,mem_union.mp h⟩
  subst j
  rw [L.binary] at h
  exact (mem_union.mp h).elim L.old L.fresh

omit [Fintype Q] in
theorem overlap {A C : Finset J} (less : holes A + holes C < X.card) (v : J) :
    ∃ x ∈ X, v + x ∈ A ∧ v + x ∈ C := by
  classical
  by_contra no
  have sub : X.image (fun x => v+x) ⊆ Aᶜ ∪ Cᶜ := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases inA : v+x ∈ A
    · exact mem_union.mpr (.inr (mem_compl.mpr (fun h => no ⟨x,hx,inA,h⟩)))
    · exact mem_union.mpr (.inl (mem_compl.mpr inA))
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective X (show Function.Injective (fun x => v+x)
    from fun _ _ h => add_left_cancel h),card_compl,card_compl] at le
  exact less.not_ge le

/-- One step within the exceptional fibre lands above an occupied
point of a connected fibre. The two indices sum to a section label. -/
theorem bridge (L : Layout M B X Y) {i : Q} (hi : i ∈ M)
    (gap : ¬ Linked X (Y i)) (v : J) :
    ∃ j ∈ M, Linked X (Y j) ∧ (i+j ∈ M ∨ i+j ∈ B) ∧
      ∃ x ∈ X, v+x ∈ Y i ∧ v+x ∈ Y j := by
  classical
  obtain ⟨j,hj,ne,hit⟩ := partner L i
  have sub : ({i,j} : Finset Q) ⊆ M := by simp [insert_subset_iff,hi,hj]
  have le : (∑ k ∈ ({i,j} : Finset Q), holes (Y k)) ≤ ∑ k ∈ M, holes (Y k) :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp [ne]),sum_singleton] at le
  exact ⟨j,hj,(L.connected i hi j hj ne).resolve_left gap,hit,overlap (le.trans_lt L.budget) v⟩

private theorem on_section (L : Layout M B X Y) {i : Q} (hi : i ∈ base M B) :
    (i,0) ∈ occupied M B X Y := by
  rcases hi with h | h | h
  · exact .inl ⟨h,L.origin⟩
  · exact .inr (.inl ⟨h,L.section_mem i h⟩)
  · exact .inr (.inr ⟨h,rfl⟩)

/-- Normalized triple-preserving labels vanish on the entire occupied
set, including every component of the exceptional fibre. -/
theorem vanish (L : Layout M B X Y) {g : Q × J → H}
    (tri : Triples (occupied M B X Y) g) (zero : ∀ x ∈ X, g (0,x) = 0)
    (sec : ∀ i ∈ base M B, g (i,0) = 0) :
    ∀ a ∈ occupied M B X Y, g a = 0 := by
  have move (i) (hi : i ∈ M) (v) (hv : v ∈ Y i) (x) (hx : x ∈ X) (h : v+x ∈ Y i) :
      g (i,v+x) = g (i,v) := by
    have eq : (i,v) + (0,x) = (i,v+x) := by simp
    have step := tri (i,v) (.inr (.inl ⟨hi,hv⟩)) (0,x) (.inl ⟨rfl,hx⟩)
      (by rw [eq]; exact .inr (.inl ⟨hi,h⟩))
    rwa [eq,zero x hx,add_zero] at step
  have tied (i) (hi : i ∈ M) (link : Linked X (Y i)) (v) (hv : v ∈ Y i) : g (i,v) = 0 := by
    have path := link v hv
    clear hv
    induction path with
    | refl => exact sec i (.inr (.inl hi))
    | tail _ edge ih =>
      obtain ⟨ha,hb,x,hx,rfl⟩ := edge
      exact (move i hi _ ha _ hx hb).trans ih
  rintro ⟨i,v⟩ h
  change (i = 0 ∧ v ∈ X) ∨ (i ∈ M ∧ v ∈ Y i) ∨ (i ∈ B ∧ v = 0) at h
  rcases h with ⟨rfl,hx⟩ | ⟨hi,hv⟩ | ⟨hi,rfl⟩
  · exact zero _ hx
  · by_cases link : Linked X (Y i)
    · exact tied _ hi link _ hv
    obtain ⟨j,hj,linked,hit,x,hx,ha,hb⟩ := bridge L hi link v
    have hz : i+j ∈ base M B := .inr hit
    have eq : (i+j, (0 : J)) + (j,v+x) = (i,v+x) := by
      simp [add_assoc,L.binary]
    have val := tri _ (on_section L hz) (j,v+x) (.inr (.inl ⟨hj,hb⟩))
      (by rw [eq]; exact .inr (.inl ⟨hi,ha⟩))
    rwa [eq,move _ hi _ hv _ hx ha,sec _ hz,tied _ hj linked _ hb,add_zero] at val
  · exact sec _ (.inr (.inr hi))

/-- Lift completeness of the enlarged quotient, given an additive
extension of the restriction to X. The resulting global map is the
sum of the two coordinate maps. -/
theorem lift (L : Layout M B X Y) {g : Q × J → H}
    (tri : Triples (occupied M B X Y) g)
    (vertical : ∃ U : J →+ H, ∀ x ∈ X, U x = g (0,x))
    (complete : ∀ f : Q → H, Triples (base M B) f →
      ∃ V : Q →+ H, ∀ i ∈ base M B, V i = f i) :
    ∃ F : Q × J →+ H, ∀ a ∈ occupied M B X Y, F a = g a := by
  obtain ⟨U,hU⟩ := vertical
  have onBase : Triples (base M B) (fun i => g (i,0)) := by
    intro i hi j hj hij
    have eq : (i,(0 : J)) + (j,0) = (i+j,0) := by simp
    simpa only [eq] using tri _ (on_section L hi) _ (on_section L hj)
      (by rw [eq]; exact on_section L hij)
  obtain ⟨V,hV⟩ := complete _ onBase
  let F : Q × J →+ H := {
    toFun := fun a => V a.1 + U a.2
    map_zero' := by simp
    map_add' := by intro a b; simp only [Prod.fst_add,Prod.snd_add,map_add]; rw [add_add_add_comm]
  }
  have rel : Triples (occupied M B X Y) (fun a => g a - F a) := by
    intro a ha b hb hab
    change g (a+b) - F (a+b) = (g a - F a) + (g b - F b)
    rw [tri a ha b hb hab,map_add,sub_add_sub_comm]
  have h0 (x) (hx : x ∈ X) : g (0,x) - F (0,x) = 0 := by simp [F,hU x hx]
  have hs (i) (hi : i ∈ base M B) : g (i,0) - F (i,0) = 0 := by simp [F,hV i hi]
  exact ⟨F,fun a ha => (sub_eq_zero.mp (vanish L rel h0 hs a ha)).symm⟩

assert_kernel_only TetraStereo.Combinatorics.ContactBridge.partner
assert_kernel_only TetraStereo.Combinatorics.ContactBridge.overlap
assert_kernel_only TetraStereo.Combinatorics.ContactBridge.bridge
assert_kernel_only TetraStereo.Combinatorics.ContactBridge.vanish
assert_kernel_only TetraStereo.Combinatorics.ContactBridge.lift

end TetraStereo.Combinatorics.ContactBridge
