import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Zorn

/-!
# Graviterra — extending a functional into a module

Over a commutative chain ring, injectivity follows from two scalar tests.
Every single equation compatible with its annihilator is solvable, and
pairwise compatible families of scalar equations have a common solution.
The proof allows arbitrary source modules and arbitrary embeddings.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Extension

open Function

variable {R M V : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V] {P : Submodule R (M × V)}

structure Tests (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] : Prop where
  chain : ∀ a b : R, a ∣ b ∨ b ∣ a
  solve : ∀ a : R, ∀ b : V, (∀ c : R, c*a = 0 → c • b = 0) → ∃ y : V, a • y = b
  joint : ∀ {ι : Type} (a : ι → R) (b : ι → V),
    (∀ i j, ∃ y : V, a i • y = b i ∧ a j • y = b j) → ∃ y : V, ∀ i, a i • y = b i

def Extends (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] : Prop :=
  ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
    (f : X →ₗ[R] Y), Injective f → ∀ g : X →ₗ[R] V, ∃ h : Y →ₗ[R] V, ∀ x, h (f x) = g x

def Single (P : Submodule R (M × V)) := ∀ z : V, ((0:M),z) ∈ P → z = 0

lemma Single.unique (h : Single P) {x : M} {a b : V}
    (ha : (x,a) ∈ P) (hb : (x,b) ∈ P) : a = b := by
  apply sub_eq_zero.mp
  apply h
  simpa only [Prod.mk_sub_mk,sub_self] using P.sub_mem ha hb

lemma Single.maximal (h : Single P) :
    ∃ Q : Submodule R (M × V), P ≤ Q ∧ Maximal Single Q := by
  apply zorn_le_nonempty₀ {Q : Submodule R (M × V) | Single Q} _ P h
  intro c hc chain y hy
  refine ⟨sSup c,?_,fun _ hz => le_sSup hz⟩
  intro z hz
  obtain ⟨D,hD,he⟩ := (Submodule.mem_sSup_of_directed ⟨y,hy⟩ chain.directedOn).mp hz
  exact (show Single D from hc hD) z he

lemma enlarge (x : M) (y : V) (hy : ∀ (a : R) (b : V), (a • x,b) ∈ P → a • y = b) :
    Single (P ⊔ Submodule.span R {(x,y)}) := by
  intro z hz
  obtain ⟨⟨v,b⟩,hv,t,ht,he⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ht
  have hu : v + a • x = 0 := congrArg Prod.fst he
  have hw : b + a • y = z := congrArg Prod.snd he
  have hv' : v = -a • x := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hu
  rw [hv'] at hv
  rw [← hw,← hy _ _ hv,neg_smul,neg_add_cancel]

namespace Tests
variable (H : Tests R V)
include H

lemma compatible_ordered (h : Single P) {x : M} {a c : R} {b d : V}
    (hp : (a • x,b) ∈ P) (hq : (c • x,d) ∈ P) (he : a ∣ c) :
    ∃ y, a • y = b ∧ c • y = d := by
  have hz (r : R) (hr : r*a = 0) : r • b = 0 := by
    apply h
    simpa only [Prod.smul_mk,smul_smul,hr,zero_smul] using P.smul_mem r hp
  obtain ⟨y,hy⟩ := H.solve _ _ hz
  obtain ⟨r,hr⟩ := he
  have hd : r • b = d := by
    apply h.unique (x := c • x) _ hq
    rw [hr,mul_comm a r,mul_smul]
    exact P.smul_mem r hp
  exact ⟨y,hy,by rw [hr,mul_comm a r,mul_smul,hy,hd]⟩

lemma extend_at (h : Single P) (x : M) :
    ∃ y, ∀ (a : R) (b : V), (a • x,b) ∈ P → a • y = b := by
  let I := {t : R × V // (t.1 • x,t.2) ∈ P}
  have hc (i j : I) : ∃ y, i.val.1 • y = i.val.2 ∧ j.val.1 • y = j.val.2 := by
    rcases H.chain i.val.1 j.val.1 with e|e
    · exact H.compatible_ordered h i.property j.property e
    obtain ⟨y,hy,hz⟩ := H.compatible_ordered h j.property i.property e
    exact ⟨y,hz,hy⟩
  obtain ⟨y,hy⟩ := H.joint (fun i : I => i.val.1) (fun i => i.val.2) hc
  exact ⟨y,fun a b hab => hy ⟨(a,b),hab⟩⟩

theorem graph_extension (h : Single P) : ∃ g : M →ₗ[R] V, ∀ x y, (x,y) ∈ P → g x = y := by
  obtain ⟨Q,hq,hmax⟩ := h.maximal
  have total (x : M) : ∃ y, (x,y) ∈ Q := by
    obtain ⟨y,hy⟩ := H.extend_at hmax.1 x
    have hl : Q ⊔ Submodule.span R {(x,y)} ≤ Q :=
      hmax.2 (enlarge x y hy) le_sup_left
    have h' : Submodule.span R {(x,y)} ≤ Q := le_sup_right.trans hl
    exact ⟨y,h' (Submodule.subset_span (Set.mem_singleton (x,y)))⟩
  choose g hg using total
  let f : M →ₗ[R] V :=
    { toFun := g
      map_add' := fun x y => hmax.1.unique (hg _) (Q.add_mem (hg x) (hg y))
      map_smul' := fun a x => hmax.1.unique (hg _) (Q.smul_mem a (hg x)) }
  exact ⟨f,fun x _ hx => hmax.1.unique (hg x) (hq hx)⟩

theorem injective_module : Extends R V := by
  intro X Y _ _ _ _ f hf g
  have hp : Single (LinearMap.range (f.prod g)) := by
    rintro z ⟨x,hx⟩
    have hz : f x = 0 := congrArg Prod.fst hx
    have he : g x = z := congrArg Prod.snd hx
    rw [← he,hf (hz.trans (map_zero f).symm),map_zero]
  obtain ⟨p,hp⟩ := H.graph_extension hp
  exact ⟨p,fun x => hp _ _ ⟨x,rfl⟩⟩

#print axioms compatible_ordered
#print axioms extend_at
#print axioms graph_extension
#print axioms injective_module

end Tests
end Graviterra.Hat.Arithmetic.Extension
