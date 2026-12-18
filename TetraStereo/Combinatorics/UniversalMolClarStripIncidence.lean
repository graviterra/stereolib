import TetraStereo.Combinatorics.UniversalMolClarStripLinear

/-! # Counts for the cells on the inside of a change

Each cell has three right incidences and three departing arcs.
A changed right site contributes one incidence, plus another if
its two boundary edges face different cells. An interior right
site contributes three. Each entering boundary arc contributes
one more edge to the closed region.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P Q : Perm I}
  {a : Chart E} {B : Finset Point} {S : Finset (Face B)}

def moved (P Q : Perm I) := univ.filter (Moves P Q)
def core (a : Chart E) (S : Finset (Face B)) := univ.filter (Local a S)
def arcs (a : Chart E) (S : Finset (Face B)) :=
  univ.filter (Touching (net a B) S)

@[simp] theorem mem_moved (r : I) : r ∈ moved P Q ↔ Moves P Q r := by simp [moved]
@[simp] theorem mem_core (r : I) : r ∈ core a S ↔ Local a S r := by simp [core]
@[simp] theorem mem_arcs (e : Edge E) : e ∈ arcs a S ↔ Touching (net a B) S e := by simp [arcs]

omit [Fintype I] in
theorem pair_second {e : Edge E} (p : PairIn (net a B) S e)
    {d : Edge E} (shared : R e = R d ∨ L e = L d) :
    Touching (net a B) S d := touch_star e d shared p

theorem three_arcs (G : Solid a B) {f : Face B} (nf : f ≠ none) :
    3 ≤ (univ.filter fun e => (net a B).s e = f).card := by
  have h : incident a f ⊆ (univ.filter fun e => (net a B).s e = f).image R := by
    intro r hr
    obtain ⟨e,eq,v⟩ := (mem_filter.mp hr).2
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,v⟩,eq⟩
  rw [← three_right G f nf]
  exact (card_le_card h).trans card_image_le

theorem local_three (G : Solid a B) {r : I} (out : none ∉ S) (m : Local a S r) :
    3 ≤ (S.filter fun f => r ∈ incident a f).card := by
  let p := a.R r
  have add (l : Point) (n : Neighbor l p) (h : face B (start p l) ∈ S) :
      face B (start p l) ∈ S.filter fun f => r ∈ incident a f := by
    have t : start p l ∈ B := by_contra fun v => out ((face_none _).mpr v ▸ h)
    obtain ⟨e,u,v⟩ := (G.cells p l n).mp (.inl t)
    exact mem_filter.mpr ⟨h,mem_filter.mpr
      ⟨mem_univ _,e,a.ri u,by simp only [net,u,v]⟩⟩
  have sub : ({face B p,face B (west p),face B (south p)} : Finset (Face B)) ⊆
      S.filter fun f => r ∈ incident a f := by
    have b := add p (.inl ⟨rfl,rfl⟩) (by rw [start₀];exact m.2.1)
    have c := add (east p) (.inr (.inl ⟨rfl,rfl⟩)) (by rw [start₁];exact m.2.2)
    have d := add (north p) (.inr (.inr ⟨rfl,rfl⟩)) (by rw [start₂];exact m.1)
    rw [start₀] at b;rw [start₁] at c;rw [start₂] at d
    exact insert_subset d (insert_subset b (singleton_subset_iff.mpr c))
  have nf (q : Point) (h : face B q ∈ S) : face B q ≠ none := fun e => out (e ▸ h)
  have ab : face B p ≠ face B (west p) := by
    intro e;have h := congrArg Prod.fst (inj_face e (nf _ m.2.1));simp [west] at h;omega
  have ac : face B p ≠ face B (south p) := by
    intro e;have h := congrArg Prod.snd (inj_face e (nf _ m.2.2));simp [south] at h;omega
  have bc : face B (west p) ≠ face B (south p) := by
    intro e;have h := congrArg Prod.fst (inj_face e (nf _ m.2.2));simp [west,south] at h
  simpa [ab,ac,bc] using card_le_card sub

variable (H : Region a P Q S)

def Region.bends (H : Region a P Q S) :=
  (moved P Q).filter fun r => H.first r ≠ H.last r

include H

theorem Region.right (G : Solid a B) {e : Edge E} (t : Touching (net a B) S e) :
    R e ∈ moved P Q ∪ core a S := by
  rw [mem_union,mem_moved,mem_core]
  by_cases x : Moves P Q (R e)
  · exact .inl x
  have v := H.no_exit e x
  have pair : PairIn (net a B) S e :=
    ⟨t.elim id v.mpr,t.elim v.mp id⟩
  exact .inr (full_row G H.out e pair (fun d h => H.no_exit d (by rw [h];exact x)))

theorem Region.left (G : Solid a B) {e : Edge E} (t : Touching (net a B) S e) :
    L e ∈ (moved P Q ∪ core a S).image P := by
  refine mem_image.mpr ⟨P.symm (L e),?_,P.apply_symm_apply _⟩
  by_cases u : Out (net a B) S e
  · obtain ⟨m,h⟩ := (H.leaves e).mp u
    rw [← h,P.symm_apply_apply];exact mem_union_left _ ((mem_moved _).mpr m)
  by_cases v : Into (net a B) S e
  · obtain ⟨m,h⟩ := (H.enters e).mp v
    rw [← h]
    exact mem_union_left _ ((mem_moved _).mpr ((step_moves ..).mpr m))
  have ok : PairIn (net a B) S e := by unfold PairIn Into Out Touching at *;tauto
  exact H.right G (e := chosen H.hp (P.symm (L e)))
    (pair_second ok (.inr (by simp)))

theorem Region.arc_bound (G : Solid a B) :
    3 * S.card + (moved P Q).card ≤ (arcs a S).card := by
  let U := univ.filter fun e => (net a B).s e ∈ S
  have size : 3 * S.card ≤ U.card := by
    calc
      _ = ∑ _f ∈ S, (3 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ f ∈ S, (univ.filter fun e => (net a B).s e = f).card :=
        sum_le_sum fun f hf => three_arcs G (fun e => H.out (e ▸ hf))
      _ = ∑ f ∈ S, ∑ _e ∈ U.filter (fun e => (net a B).s e = f), (1 : ℕ) := by
        apply sum_congr rfl
        intro f hf
        have eq : U.filter (fun e => (net a B).s e = f) =
            univ.filter (fun e => (net a B).s e = f) := by
          ext e
          simp only [U,mem_filter,mem_univ,true_and]
          exact and_iff_right_of_imp fun t => t.symm ▸ hf
        simp [eq]
      _ = U.card := by
        rw [sum_fiberwise_of_maps_to (g := (net a B).s) (fun _ hu => (mem_filter.mp hu).2)]
        simp [U]
  have dis : Disjoint U ((moved P Q).image (chosen H.hq)) := by
    apply disjoint_left.mpr
    intro e hu he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    exact (H.stop ((mem_moved r).mp hr)).1 (mem_filter.mp hu).2
  have sub : U ∪ (moved P Q).image (chosen H.hq) ⊆ arcs a S := by
    intro e h
    apply (mem_arcs _).mpr
    rcases mem_union.mp h with l|r
    · exact .inl (mem_filter.mp l).2
    obtain ⟨i,hi,rfl⟩ := mem_image.mp r
    exact .inr (H.stop ((mem_moved i).mp hi)).2
  have inj : Function.Injective (chosen H.hq) := fun _ _ h => congrArg R h
  have h := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ inj] at h
  omega

assert_kernel_only Region.arc_bound
end
end TetraStereo.Clar.Hex.Strip
