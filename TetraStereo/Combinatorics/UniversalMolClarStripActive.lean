import TetraStereo.Combinatorics.UniversalMolClarStripChain

/-! # Straight strips in the active union at equality

Given as many disjoint varying closed cuts as the Clar number,
there is exactly one nonsingleton-bond component per cut. Every
such component is the perimeter of a straight chain, possibly
with additional internal bonds. The rest are fixed dimers.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P : Perm I}
  {A : Finset (Perm I)} {n : ℕ} {U : Fin n → Finset (Sites I)}
  {a : Chart E} {B : Finset Point} {S : Fin n → Finset (Face B)}

structure Active (a : Chart E) (A : Finset (Perm I)) (P : Perm I)
    (U : Fin n → Finset (Sites I)) (S : Fin n → Finset (Face B)) : Prop where
  base : P ∈ A
  simultaneous : ∃ Z q, Family a Z q S
  chain : ∀ i, Chain a A (S i)
  identify : ∀ i, sites a (S i) = U i ∩ block P (Mobile A P)
  apart : ∀ i j, i ≠ j → Disjoint (sites a (S i)) (sites a (S j))
  disjoint : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  fixed : ∀ r, (∀ i, Sum.inr r ∉ sites a (S i)) → ∀ Q ∈ A, Q r = P r

theorem Cuts.active (C : Cuts E A P U) (G : Solid a B) (cl : ClarNumber E n) :
    ∃ S : Fin n → Finset (Face B), Active a A P U S := by
  choose S h env using fun i => (C.one i).envelope G
  obtain ⟨Z,q,W⟩ := C.family G env cl
  obtain ⟨m,M⟩ := optimum G W.sw.base cl
  have seg := W.segment G M
  have eq (i) : sites a (S i) = U i ∩ block P (Mobile A P) :=
    (W.reg i).identify G (seg i) (env i) C.base C.allowed (C.closed _ C.base i)
  have apart (i j) (ne : i ≠ j) : Disjoint (sites a (S i)) (sites a (S j)) := by
    rw [eq,eq]
    exact Disjoint.mono inter_subset_left inter_subset_left (C.sep _ _ ne)
  refine ⟨S,C.base,⟨Z,q,W⟩,fun i => (W.reg i).chain G (seg i) (env i) C.allowed,
    eq,apart,fun i j ne => separate_cells G (seg i).out (apart i j ne),?_⟩
  intro r off Q hq
  by_contra k
  have live : Mobile A P r := ⟨Q,hq,k⟩
  obtain ⟨i,t⟩ := C.cover G cl live
  apply off i
  rw [eq,mem_inter,in_block]
  exact ⟨t,live⟩

/-- The active-union theorem, directly in terms of a supported set of matchings. -/
theorem active (G : Solid a B) (cl : ClarNumber E n)
    (A : Finset (Perm I)) (P : Perm I) (base : P ∈ A)
    (allowed : ∀ Q ∈ A, Allowed E Q) (U : Fin n → Finset (Sites I))
    (sep : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (closed : ∀ Q ∈ A, ∀ i, internal Q (U i))
    (rich : ∀ i, ∃ Q ∈ A, ∃ r, Sum.inr r ∈ U i ∧ Q r ≠ P r) :
    ∃ S : Fin n → Finset (Face B), Active a A P U S :=
  (show Cuts E A P U from ⟨base,allowed,sep,closed,rich⟩).active G cl

variable (D : Active a A P U S)
include D

theorem Active.inside (i) : sites a (S i) ⊆ U i := by rw [D.identify];exact inter_subset_left

theorem Active.right (i r) :
    Sum.inr r ∈ sites a (S i) ↔ Sum.inr r ∈ U i ∧ Mobile A P r := by
  rw [D.identify,mem_inter,in_block]

theorem Active.cases (v : Sites I) :
    (∃ i, cluster A v = sites a (S i)) ∨
      ∃ r, (∀ Q ∈ A, Q r = P r) ∧ cluster A v = {.inr r,.inl (P r)} := by
  obtain ⟨r,k⟩ : ∃ r, cluster A v = cluster A (.inr r) := by
    cases v with
    | inr r => exact ⟨r,rfl⟩
    | inl l =>
      refine ⟨P.symm l,Subset.antisymm ?_ ?_⟩
      · apply cluster_sub (cluster_closed A _)
        have m := (cluster_closed A (.inr (P.symm l)) P D.base (P.symm l)).mpr (cluster_self _ _)
        rwa [P.apply_symm_apply] at m
      exact cluster_sub (cluster_closed A _)
        ((cluster_closed A (.inl l) P D.base (P.symm l)).mp
          (by rw [P.apply_symm_apply];exact cluster_self _ _))
  rw [k]
  by_cases y : ∃ i, Sum.inr r ∈ sites a (S i)
  · obtain ⟨i,m⟩ := y
    exact .inl ⟨i,(D.chain i).component _ m⟩
  push Not at y
  exact .inr ⟨r,D.fixed r y,cluster_pair D.base (D.fixed r y)⟩

theorem Active.enumerate :
    (univ.image (cluster A)).filter (fun V => 2 < V.card) =
      univ.image (fun i => sites a (S i)) := by
  ext V
  constructor
  · intro m
    obtain ⟨h,k⟩ := mem_filter.mp m
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    rcases D.cases v with ⟨i,eq⟩|⟨r,_,eq⟩
    · exact mem_image.mpr ⟨i,mem_univ _,eq.symm⟩
    rw [eq] at k
    exact (not_lt_of_ge card_le_two k).elim
  intro m
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  obtain ⟨v,hv⟩ := card_pos.mp ((by decide : 0 < 2).trans (D.chain i).large)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨v,mem_univ _,(D.chain i).component _ hv⟩,(D.chain i).large⟩

theorem Active.count :
    ((univ.image (cluster A)).filter (fun V => 2 < V.card)).card = n := by
  have inj : Function.Injective (fun i => sites a (S i)) := by
    intro i j eq
    obtain ⟨v,hv⟩ := card_pos.mp ((by decide : 0 < 2).trans (D.chain i).large)
    change sites a (S i) = sites a (S j) at eq
    exact by_contra fun ne => disjoint_left.mp (D.apart i j ne) hv (eq ▸ hv)
  rw [D.enumerate,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

assert_kernel_only active
assert_kernel_only Active.count
end
end TetraStereo.Clar.Hex.Strip
