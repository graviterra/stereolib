import TetraStereo.Gaussian.HatArithmeticColumns

/-!
# Graviterra — diagonalization without a closedness hypothesis

Assume a module with the property `Split R V` and a spherically complete
truncated valuation on R whose order detects divisibility. Every additive
subgroup of a finite power of V invariant under the action of all module
endomorphisms becomes a product of invariant unary sets under a natural
change of coordinates. The same transformation acts as the identity
outside the coordinates being treated.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Extension

open Set

variable {R V I : Type} [CommRing R] [AddCommGroup V] [Module R V]

def removeAt (P : AddSubgroup (I → V)) (j : I) : AddSubgroup (I → V) where
  carrier := {x | x ∈ P ∧ x j = 0}
  zero_mem' := ⟨P.zero_mem,rfl⟩
  add_mem' := fun {x y} hx hy => ⟨P.add_mem hx.1 hy.1,by rw [Pi.add_apply,hx.2,hy.2,zero_add]⟩
  neg_mem' := fun {x} hx => ⟨P.neg_mem hx.1,by rw [Pi.neg_apply,hx.2,neg_zero]⟩

def atRow (P : AddSubgroup (I → V)) (j : I) := {v : V | ∃ x ∈ P, x j = v}

def Part (R : Type) [CommRing R] [Module R V] (K : Set V) : Prop :=
  0 ∈ K ∧ ∀ T : Module.End R V, ∀ x ∈ K, T x ∈ K

theorem removal (P : AddSubgroup (I → V)) (j : I) (c : I → R)
    (hc : c j = 1) (h : ∀ x ∈ P, column c (x j) ∈ P) (x : I → V) :
    x ∈ P ↔ x j ∈ atRow P j ∧ x - column c (x j) ∈ removeAt P j := by
  constructor
  · intro hx
    refine ⟨⟨x,hx,rfl⟩,P.sub_mem hx (h x hx),?_⟩
    change x j - c j • x j = 0
    rw [hc,one_smul,sub_self]
  rintro ⟨⟨y,hy,he⟩,hx⟩
  have t := h y hy
  rw [he] at t
  simpa only [sub_add_cancel] using P.add_mem hx.1 t

variable [Fintype I] (H : Split R V) (w : Valued R)
  (detect : ∀ a b, w.v a ≤ w.v b → a ∣ b) (sph : w.Spherical)
include H w detect sph

theorem partial_product (s : Finset I) (P : AddSubgroup (I → V))
    (hp : Invariant R (P : Set (I → V))) (supp : Supported s P) :
    ∃ (E : (I → V) ≃ₗ[R] (I → V)) (K : I → Set V),
      Natural E ∧ (∀ x i, i ∉ s → E x i = x i) ∧
      (∀ x, (∀ i ∈ s, x i = 0) → E x = x) ∧ (∀ i, Part R (K i)) ∧
      ∀ x, x ∈ P ↔ ∀ i, E x i ∈ K i := by
  classical
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · refine ⟨LinearEquiv.refl R _,fun _ => {0},fun _ _ => rfl,fun _ _ _ => rfl,
        fun _ _ => rfl,fun _ => ⟨rfl,?_⟩,fun x => ?_⟩
      · rintro T _ rfl
        exact map_zero T
      exact ⟨fun hx i => supp x hx i (Finset.notMem_empty _),
        fun h => (show x = 0 from funext h).symm ▸ P.zero_mem⟩
    obtain ⟨j,hj,c,hc,hout,hcol⟩ := uniform_column H P hp w detect sph hs supp
    let Q := removeAt P j
    have hq : Invariant R (Q : Set (I → V)) := by
      intro T x hx
      exact ⟨hp T _ hx.1,(congrArg T hx.2).trans (map_zero _)⟩
    have hqs : Supported (s.erase j) Q := by
      intro x hx i hi
      by_cases e : i = j
      · exact e.symm ▸ hx.2
      exact supp x hx.1 i (fun h => hi (Finset.mem_erase.mpr ⟨e,h⟩))
    obtain ⟨F,K,hF,fix,ident,parts,hK⟩ := ih _ (Finset.erase_ssubset hj) Q hq hqs
    let d := Function.update c j 0
    have hd : d j = 0 := Function.update_self j _ _
    let A := changeRow V j d hd
    let E := A.trans F
    let L := Function.update K j (atRow P j)
    have work (x : I → V) : E x = F (x - column c (x j)) + Function.update (0 : I → V) j (x j) := by
      let z := Function.update (0 : I → V) j (x j)
      have hz : F z = z := ident z (fun i hi => by
        simp only [z,Function.update_of_ne (Finset.mem_erase.mp hi).1,Pi.zero_apply])
      have ha : A x = (x - column c (x j)) + z := by
        funext i
        change x i - d i • x j = (x i - c i • x j) + z i
        by_cases e : i = j
        · subst i
          simp only [hd,hc,z,Function.update_self,zero_smul,one_smul,sub_zero,sub_self,zero_add]
        simp only [d,z,Function.update_of_ne e,Pi.zero_apply,add_zero]
      change F (A x) = F _ + z
      rw [ha,map_add,hz]
    have old (x : I → V) (i : I) (hi : i ∉ s) : A x i = x i := by
      have e : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp only [A,change_apply,d,Function.update_of_ne e,hout i hi,zero_smul,sub_zero]
    refine ⟨E,L,?_,?_,?_,?_,?_⟩
    · intro T x
      exact (congrArg F (change_commutes j d hd T x)).trans (hF T (A x))
    · intro x i hi
      exact (fix _ _ (fun he => hi (Finset.mem_of_mem_erase he))).trans (old x i hi)
    · intro x hx
      have ha : A x = x := by
        funext i
        simp only [A,change_apply,hx j hj,smul_zero,sub_zero]
      change F (A x) = x
      rw [ha]
      exact ident _ (fun _ hi => hx _ (Finset.mem_of_mem_erase hi))
    · intro i
      by_cases e : i = j
      · subst i
        rw [show L j = atRow P j from Function.update_self _ _ _]
        refine ⟨⟨0,P.zero_mem,rfl⟩,?_⟩
        rintro T _ ⟨x,hx,rfl⟩
        exact ⟨_,hp T x hx,rfl⟩
      exact (show L i = K i from Function.update_of_ne e _ _).symm ▸ parts i
    intro x
    let y := x - column c (x j)
    have hzero : F y j = 0 := by
      rw [fix _ _ (Finset.notMem_erase _ _)]
      change x j - c j • x j = 0
      rw [hc,one_smul,sub_self]
    have hj' : E x j = x j := by
      rw [work,Pi.add_apply,Function.update_self,hzero,zero_add]
    have other (i) (hi : i ≠ j) : E x i = F y i := by
      rw [work,Pi.add_apply,Function.update_of_ne hi,Pi.zero_apply,add_zero]
    rw [removal P j c hc hcol,hK]
    constructor
    · rintro ⟨hx,hy⟩ i
      by_cases e : i = j
      · subst i
        rw [hj',show L j = atRow P j from Function.update_self _ _ _]
        exact hx
      rw [other i e,show L i = K i from Function.update_of_ne e _ _]
      exact hy i
    intro h
    refine ⟨?_,fun i => ?_⟩
    · have he := h j
      rwa [hj',show L j = atRow P j from Function.update_self _ _ _] at he
    by_cases e : i = j
    · subst i
      exact hzero.symm ▸ (parts j).1
    have he := h i
    rw [other i e,show L i = K i from Function.update_of_ne e _ _] at he
    exact he

theorem full_product (P : AddSubgroup (I → V)) (hp : Invariant R (P : Set (I → V))) :
    ∃ (E : (I → V) ≃ₗ[R] (I → V)) (K : I → Set V),
      Natural E ∧ (∀ i, Part R (K i)) ∧ ∀ x, x ∈ P ↔ ∀ i, E x i ∈ K i := by
  obtain ⟨E,K,he,_,_,hk,h⟩ := partial_product H w detect sph Finset.univ P hp
    (fun _ _ i hi => (hi (Finset.mem_univ i)).elim)
  exact ⟨E,K,he,hk,h⟩

#print axioms removal
#print axioms partial_product
#print axioms full_product

end Graviterra.Hat.Arithmetic.Extension
