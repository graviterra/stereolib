import TetraStereo.Gaussian.HatArithmeticBalls
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Module.Pi

/-!
# Graviterra — nested affine cosets in finite scalar powers

Spherical completeness for weak valuation balls suffices even for
nested affine cosets whose defining submodules need not be principal.
Unless there is a least coset, each coset contains a weak ball
containing a later coset. Projecting one coordinate at a time then
handles arbitrary finite scalar powers.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Valued

open Set

variable {R V I J : Type} [CommRing R] [AddCommGroup V] [Module R V]

def Flat (R : Type) [CommRing R] [Module R V] (P : Set V) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, ∀ a : R, x + a • (y-z) ∈ P

def Nested (P : J → Set V) : Prop := ∀ i j, P i ⊆ P j ∨ P j ⊆ P i

variable (w : Valued R) (detect : ∀ x y, w.v x ≤ w.v y → x ∣ y) (sph : w.Spherical)
include w detect

lemma affine_member {P : Set R} (h : Flat R P) {x y z u : R}
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (he : w.v (y-z) ≤ w.v (u-x)) :
    u ∈ P := by
  obtain ⟨a,ha⟩ := detect _ _ he
  have ht := h _ hx _ hy _ hz a
  rwa [smul_eq_mul,mul_comm,← ha,add_comm,sub_add_cancel] at ht

include sph

theorem nested_scalar (P : J → Set R) (h : ∀ i, (P i).Nonempty)
    (f : ∀ i, Flat R (P i)) (n : Nested P) :
    ∃ x, ∀ i, x ∈ P i := by
  by_cases e : ∃ i, ∀ j, P i ⊆ P j
  · obtain ⟨i,hi⟩ := e
    obtain ⟨x,hx⟩ := h i
    exact ⟨x,fun j => hi j hx⟩
  choose k hk using fun i => not_forall.mp (show ¬ ∀ j, P i ⊆ P j from fun h => e ⟨i,h⟩)
  have le (i) := (n i (k i)).resolve_left (hk i)
  choose u hu hv using fun i => Set.not_subset.mp (hk i)
  choose c hc using fun i => h (k i)
  let r i := w.v (u i - c i)
  have b (i) {x y : R} (hx : x ∈ P (k i)) (hy : y ∈ P (k i)) : r i ≤ w.v (y-x) :=
    le_of_not_gt fun e => hv i (w.affine_member detect (f _) (hc i) hy hx e.le)
  have pair (i j) : min (r i) (r j) ≤ w.v (c j - c i) := by
    rcases n (k i) (k j) with t|t
    · exact (min_le_right _ _).trans (b j (t (hc i)) (hc j))
    exact (min_le_left _ _).trans (b i (hc i) (t (hc j)))
  obtain ⟨x,hx⟩ := sph c r pair
  exact ⟨x,fun i => w.affine_member detect (f i) (le i (hc i)) (hu i) (le i (hc i)) (hx i)⟩

theorem nested_finite [Fintype I] (P : J → Set (I → R)) (h : ∀ i, (P i).Nonempty)
    (f : ∀ i, Flat R (P i)) (n : Nested P) :
    ∃ x, ∀ i, x ∈ P i := by
  classical
  have step (s : Finset I) : ∃ x : I → R, ∀ i, ∃ y ∈ P i, ∀ j ∈ s, y j = x j := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨0,fun i => (h i).imp fun _ hy => ⟨hy,fun j hj => (Finset.notMem_empty j hj).elim⟩⟩
    | @insert j s _ ih =>
      obtain ⟨x,hx⟩ := ih
      let C := fun i => {c : R | ∃ y ∈ P i, (∀ k ∈ s, y k = x k) ∧ y j = c}
      have hc (i) : (C i).Nonempty := by
        obtain ⟨y,hy,he⟩ := hx i
        exact ⟨_,y,hy,he,rfl⟩
      have fc (i) : Flat R (C i) := by
        rintro _ ⟨a,ha,ea,rfl⟩ _ ⟨b,hb,eb,rfl⟩ _ ⟨d,hd,ed,rfl⟩ t
        refine ⟨_,f i _ ha _ hb _ hd t,fun k hk => ?_,rfl⟩
        simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,ea k hk,eb k hk,ed k hk,
          sub_self,smul_zero,add_zero]
      have lift {a b} (hl : P a ⊆ P b) : C a ⊆ C b := by
        rintro _ ⟨y,hy,e⟩
        exact ⟨y,hl hy,e⟩
      obtain ⟨c,he⟩ := w.nested_scalar detect sph C hc fc (fun i l => (n i l).imp lift lift)
      refine ⟨Function.update x j c,fun i => ?_⟩
      obtain ⟨y,hy,hs,hj⟩ := he i
      refine ⟨y,hy,fun k hk => ?_⟩
      by_cases e : k = j
      · rw [e,Function.update_self,hj]
      rw [Function.update_of_ne e,hs _ ((Finset.mem_insert.mp hk).resolve_left e)]
  obtain ⟨x,hx⟩ := step Finset.univ
  refine ⟨x,fun i => ?_⟩
  obtain ⟨y,hy,he⟩ := hx i
  rwa [← show y = x from funext fun j => he j (Finset.mem_univ _)]

#print axioms affine_member
#print axioms nested_scalar
#print axioms nested_finite

end Graviterra.Hat.Arithmetic.Valued
