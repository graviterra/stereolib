import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Graviterra — Cauchy interpolation of hidden graph witnesses

The calculation for DEGREE.md uses vectors over the auxiliary scalar field.
We prove injectivity for arbitrary vector-valued coordinates directly, by
eliminating one pole and one evaluation point, with no finiteness assumption
on the vector space. Then the same transformation is used on the witnesses.
-/

noncomputable section
namespace Graviterra.ScalarCauchy

open Finset Function

variable {K V E I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E]

lemma eliminate (a b u v : K) (ha : a ≠ v) (hb : b ≠ v) :
    (a-u) * (a-v)⁻¹ - (b-u) * (b-v)⁻¹ =
      (b-a) * ((a-v)⁻¹ * ((v-u) / (b-v))) := by
  have h := sub_ne_zero.mpr ha
  have h' := sub_ne_zero.mpr hb
  field_simp
  ring

theorem kernel_zero (s t : I → K) (hs : Injective s) (ht : Injective t)
    (apart : ∀ i j, s i ≠ t j) (F : Finset I) (x : I → V)
    (h : ∀ i ∈ F, ∑ j ∈ F, (s i - t j)⁻¹ • x j = 0) :
    ∀ j ∈ F, x j = 0 := by
  classical
  induction F using Finset.induction_on generalizing x with
  | empty => simp
  | @insert r F hr ih =>
    let y := fun j => ((t j - t r) / (s r - t j)) • x j
    have hy (i) (hi : i ∈ F) : ∑ j ∈ F, (s i - t j)⁻¹ • y j = 0 := by
      have hn : s r - s i ≠ 0 := sub_ne_zero.mpr (hs.ne (ne_of_mem_of_not_mem hi hr).symm)
      apply (smul_eq_zero.mp (show (s r - s i) •
          (∑ j ∈ F, (s i - t j)⁻¹ • y j) = 0 from ?_)).resolve_left hn
      have key : (s i - t r) • (∑ j ∈ insert r F, (s i - t j)⁻¹ • x j) -
          (s r - t r) • (∑ j ∈ insert r F, (s r - t j)⁻¹ • x j) = 0 := by
        rw [h i (mem_insert_of_mem hi), h r (mem_insert_self ..), smul_zero, smul_zero, sub_zero]
      rw [smul_sum, smul_sum, ← sum_sub_distrib, sum_insert hr] at key
      have he : (s i - t r) • (s i - t r)⁻¹ • x r -
          (s r - t r) • (s r - t r)⁻¹ • x r = 0 := by
        rw [smul_inv_smul₀ (sub_ne_zero.mpr (apart _ _)),
            smul_inv_smul₀ (sub_ne_zero.mpr (apart _ _)), sub_self]
      rw [he,zero_add] at key
      rw [smul_sum]
      refine Eq.trans (sum_congr rfl ?_) key
      intro j _
      simp only [y, smul_smul, ← sub_smul, eliminate (s i) (s r) (t r) (t j)
        (apart i j) (apart r j)]
    have hz (j) (hj : j ∈ F) : x j = 0 := by
      have hn := div_ne_zero (sub_ne_zero.mpr (ht.ne (ne_of_mem_of_not_mem hj hr)))
        (sub_ne_zero.mpr (apart r j))
      exact (smul_eq_zero.mp (ih y hy j hj)).resolve_left hn
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · have h0 := h j (mem_insert_self ..)
      rw [sum_insert hr, sum_eq_zero (fun i hi => by rw [hz i hi, smul_zero]),add_zero] at h0
      exact (smul_eq_zero.mp h0).resolve_left (inv_ne_zero (sub_ne_zero.mpr (apart _ _)))
    exact hz _ hj

variable [Fintype I]

def transform (s t : I → K) : (I → V) →ₗ[K] (I → V) where
  toFun x i := ∑ j, (s i - t j)⁻¹ • x j
  map_add' x y := by ext i; simp [smul_add, sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    exact sum_congr rfl (fun _ _ => smul_comm ..)

theorem injective (s t : I → K) (hs : Injective s) (ht : Injective t)
    (apart : ∀ i j, s i ≠ t j) : Injective (transform (V := V) s t) := by
  intro x y he
  have h : transform s t (x-y) = 0 := by rw [map_sub,he,sub_self]
  apply sub_eq_zero.mp
  exact funext fun i => kernel_zero s t hs ht apart univ (x-y)
    (fun j _ => congrFun h j) i (mem_univ i)

variable (L : Submodule K ((V × V) × (E × E))) (u : K) (s t : I → K)

/-- Agreement with u at a given scalar parameter. -/
def agreement (r : K) : Set V :=
  {x | ∃ e, ((x,u • x),(e,r • e)) ∈ L}

/-- Agreement simultaneously in all slots, with the total witness retained. -/
def pool : Submodule K ((I → V) × E) where
  carrier := {z | ∃ e : I → E, ∑ j, e j = z.2 ∧
    ∀ j, ((z.1 j, u • z.1 j), (e j,t j • e j)) ∈ L}
  zero_mem' := by
    refine ⟨0,by simp,?_⟩
    intro j
    simp only [Prod.fst_zero, Pi.zero_apply, smul_zero]
    exact L.zero_mem
  add_mem' := by
    rintro x y ⟨e,rfl',he⟩ ⟨f,rfl'',hf⟩
    refine ⟨e+f,by simp only [Pi.add_apply, sum_add_distrib, rfl', rfl'', Prod.snd_add],?_⟩
    intro j
    simp only [Prod.fst_add, Pi.add_apply, smul_add]
    exact L.add_mem (he j) (hf j)
  smul_mem' := by
    rintro c x ⟨e,hsum,he⟩
    refine ⟨c • e,by simp only [Pi.smul_apply, ← smul_sum, hsum, Prod.smul_snd],?_⟩
    intro j
    simp only [Prod.smul_fst, Pi.smul_apply]
    rw [smul_comm u c, smul_comm (t j) c]
    exact L.smul_mem c (he j)

def allowed : Set (I → V) := {x | ∀ i, x i ∈ agreement L u (s i)}

def cancel : Set (I → V) := {x | (x,0) ∈ pool L u t}

theorem projected : Prod.fst '' (pool L u t : Set ((I → V) × E)) = allowed L u t := by
  ext x
  constructor
  · rintro ⟨z,⟨e,_,he⟩,rfl⟩ i
    exact ⟨e i,he i⟩
  · intro h
    change ∀ i, ∃ a, ((x i,u • x i),(a,t i • a)) ∈ L at h
    choose e he using h
    exact ⟨(x,∑ i, e i),⟨e,rfl,he⟩,rfl⟩

theorem cancel_transform (apart : ∀ i j, s i ≠ t j) :
    transform s t '' cancel L u t ⊆ allowed L u s := by
  rintro _ ⟨x,⟨e,he,h⟩,rfl⟩ i
  change ∑ j, e j = 0 at he
  let w := fun j => (s i - t j)⁻¹
  have last (j : I) : s i • (w j • e j) = w j • (t j • e j) + e j := by
    have hh : (s i - t j) • (w j • e j) = e j :=
      smul_inv_smul₀ (sub_ne_zero.mpr (apart i j)) (e j)
    rw [sub_smul, sub_eq_iff_eq_add] at hh
    rw [hh, smul_comm (t j) (w j), add_comm]
  let z := fun j => w j • ((x j,u • x j),(e j,t j • e j))
  have hz : ∑ j, z j ∈ L := L.sum_mem fun j _ => L.smul_mem _ (h j)
  let y := ∑ j, w j • x j
  let f := ∑ j, w j • e j
  have eq : ∑ j, z j = ((y,u • y),(f,s i • f)) := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · simp only [z, Prod.fst_sum, Prod.smul_fst, y]
    · simp only [z, Prod.fst_sum, Prod.snd_sum, Prod.smul_snd, Prod.smul_fst, y, smul_sum]
      exact sum_congr rfl (fun _ _ => smul_comm ..)
    · simp only [z, Prod.fst_sum, Prod.snd_sum, Prod.smul_snd, Prod.smul_fst, f]
    · simp only [z, Prod.snd_sum, Prod.smul_snd, f, smul_sum, last, sum_add_distrib, he, add_zero]
  rw [eq] at hz
  exact ⟨f,hz⟩

#print axioms projected
#print axioms cancel_transform
#print axioms kernel_zero
#print axioms injective

end Graviterra.ScalarCauchy
