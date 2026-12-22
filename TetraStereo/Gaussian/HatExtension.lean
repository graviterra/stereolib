import TetraStereo.Gaussian.ScalarLift
import Mathlib.Order.Zorn

/-!
# Graviterra — exact tuple orbits by positive extension

Here only the forward implication for each test is retained. This permits
a maximal-relation argument without a cardinal bound. The target uses the
coset condition only on the positive fibres actually demanded.
-/

noncomputable section
namespace Graviterra.Hat.Extension

open Set Function Cardinal ScalarFibres ScalarWitness ScalarLift
open scoped Cardinal

variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {D : Language}

def Good (M : Model D V κ) (s : Set (V × V)) : Prop :=
  ∀ {I : Type} [Fintype I] (u : I → V × V), (∀ i, u i ∈ s) → ∀ P : D.Pred I,
    Prod.fst ∘ u ∈ M.ev P → Prod.snd ∘ u ∈ M.ev P

variable (M : Model D V κ)

theorem extend_one {s : Set (V × V)} (hs : Good M s) (a : V) :
    ∃ b, Good M (insert (a,b) s) := by
  let x := fun i : s => i.val.1
  let y := fun i : s => i.val.2
  let R := {c : Constraint D s // a ∈ fibre M x c}
  have transfer (t : Finset s) (P : D.Pred ↥t) :
      (fun j : t => x j) ∈ M.ev P → (fun j : t => y j) ∈ M.ev P :=
    hs (fun j : t => j.val.val) (fun j => j.val.property) P
  have hw : a ∈ fibre M x Constraint.wide := by simp [fibre,Constraint.wide,M.full]
  letI : Nonempty R := ⟨⟨Constraint.wide,hw⟩⟩
  have feas (i : R) : (fibre M y i.val).Nonempty :=
    (M.drop i.val.P _).mp (transfer i.val.t _ ((M.drop i.val.P _).mpr ⟨a,i.property⟩))
  have cos (i : R) : ∃ L, ∀ b ∈ fibre M y i.val, ∀ v,
      v ∈ fibre M y i.val ↔ v - b ∈ M.sub L :=
    ⟨D.direction i.val.P,fibre_coset M y i.val⟩
  have directed (i j : R) : ∃ k : R, fibre M y k.val ⊆ fibre M y i.val ∩ fibre M y j.val :=
    ⟨⟨i.val.conj j.val,(Constraint.conj_iff M x _ _ _).mpr ⟨i.property,j.property⟩⟩,
      fun _ hv => (Constraint.conj_iff M y _ _ _).mp hv⟩
  obtain ⟨b,hb⟩ := M.compact (fun i : R => fibre M y i.val) feas cos directed
  refine ⟨b,?_⟩
  intro I _ u hu P h
  obtain ⟨t,f,he⟩ := unpack (a,b) u hu
  have px : Prod.fst ∘ u = plug (fun j : t => x j) a ∘ f := by
    rw [he]
    funext i
    simp only [comp_apply]
    cases f i <;> rfl
  have py : Prod.snd ∘ u = plug (fun j : t => y j) b ∘ f := by
    rw [he]
    funext i
    simp only [comp_apply]
    cases f i <;> rfl
  rw [px,← M.pull] at h
  rw [py,← M.pull]
  exact hb ⟨⟨t,D.pull f P⟩,h⟩

lemma finite_piece {Z : Type} {c : Set (Set Z)} (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty)
    [Fintype I] (u : I → Z) (hu : ∀ i, u i ∈ ⋃₀ c) :
    ∃ s ∈ c, ∀ i, u i ∈ s := by
  classical
  have h (t : Finset I) : ∃ s ∈ c, ∀ i ∈ t, u i ∈ s := by
    induction t using Finset.induction_on with
    | empty => exact ⟨_,hne.choose_spec,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨s,hs,ht⟩ := ih
      obtain ⟨r,hr,hi⟩ := mem_sUnion.mp (hu i)
      obtain ⟨k,hk,hsk,hrk⟩ := hc.directedOn s hs r hr
      refine ⟨k,hk,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hrk hi
      exact hsk (ht j hj)
  obtain ⟨s,hs,ht⟩ := h Finset.univ
  exact ⟨s,hs,fun i => ht i (Finset.mem_univ i)⟩

theorem maximal {r : Set (V × V)} (hr : Good M r) :
    ∃ s : Set (V × V), r ⊆ s ∧ Good M s ∧ ∀ x, ∃ y, (x,y) ∈ s := by
  have upper (c : Set (Set (V × V))) (h : c ⊆ {s | Good M s})
      (hc : IsChain (· ⊆ ·) c) (ne : c.Nonempty) :
      ∃ s ∈ {s | Good M s}, ∀ t ∈ c, t ⊆ s := by
    refine ⟨⋃₀ c,?_,fun t ht => subset_sUnion_of_mem ht⟩
    intro I _ u hu
    obtain ⟨t,ht,hut⟩ := finite_piece hc ne u hu
    exact (show Good M t from h ht) u hut
  obtain ⟨s,hrs,hs,hm⟩ := zorn_subset_nonempty {s | Good M s} upper r hr
  refine ⟨s,hrs,hs,?_⟩
  intro x
  obtain ⟨y,hy⟩ := extend_one M hs x
  exact ⟨y,hm hy (subset_insert _ _) (mem_insert _ _)⟩

variable {K : Type} [Field K] [Module K V]

def Keeps (T : Module.End K V) : Prop :=
  ∀ {J : Type} [Fintype J] (P : D.Pred J) (u : J → V), u ∈ M.ev P → T ∘ u ∈ M.ev P

theorem orbit (L : LinearLanguage M M K) [Fintype I] (x y : I → V)
    (h : ∀ P : D.Pred I, x ∈ M.ev P → y ∈ M.ev P) :
    ∃ T : Module.End K V, Keeps M T ∧ T ∘ x = y := by
  let r := range (fun i => (x i,y i))
  have hr : Good M r := by
    intro J _ u hu P hx
    choose f hf using hu
    have he : u = (fun i => (x i,y i)) ∘ f := (funext hf).symm
    rw [he] at hx ⊢
    exact (M.pull f P y).mp (h _ ((M.pull f P x).mpr hx))
  obtain ⟨s,hrs,hs,ht⟩ := maximal M hr
  choose f hf using ht
  have agree (a b : V) (hab : (a,b) ∈ s) : f a = b := by
    obtain ⟨P,hp,_⟩ := L.scalar 1
    have he := hs (pair (a,f a) (a,b)) (by rintro (_|_); exact hf a; exact hab) P
    rw [hp,hp] at he
    simpa only [one_smul] using he (one_smul K a)
  have keep {J : Type} [Fintype J] (P : D.Pred J) (u : J → V)
      (hu : u ∈ M.ev P) : f ∘ u ∈ M.ev P :=
    hs (fun j => (u j,f (u j))) (fun j => hf _) P hu
  have add (a b : V) : f (a+b) = f a + f b := by
    obtain ⟨P,hp,_⟩ := L.sum
    exact ((hp _).mp (keep P (plug (pair a b) (a+b)) ((hp _).mpr rfl))).symm
  have smul (q : K) (a : V) : f (q • a) = q • f a := by
    obtain ⟨P,hp,_⟩ := L.scalar q
    exact ((hp _).mp (keep P (pair a (q • a)) ((hp _).mpr rfl))).symm
  let T : Module.End K V := { toFun := f, map_add' := add, map_smul' := smul }
  exact ⟨T,keep,funext fun i => agree _ _ (hrs (mem_range_self i))⟩

#print axioms extend_one
#print axioms maximal
#print axioms orbit

end Graviterra.Hat.Extension
