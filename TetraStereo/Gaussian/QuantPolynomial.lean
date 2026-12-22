import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Graviterra — polynomial sections in unnormalized Lagrange coordinates

Use the monic basis with the i-th node omitted. The leading wire coefficient
is then the plain sum. The very same calculation works at the nodes and
at every further shift, without division by a difference of parameters.
-/

noncomputable section
namespace Graviterra.QuantPolynomial
open Finset

variable {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E] {n : ℕ}
variable (t : Fin n → K)

def basis (i : Fin n) (z : K) := ∏ j ∈ univ.erase i, (z - t j)

theorem node (ht : Function.Injective t) (i j : Fin n) :
    basis t i (t j) ≠ 0 ↔ i = j := by
  constructor
  · intro h
    by_contra e
    exact h (prod_eq_zero (mem_erase.mpr ⟨Ne.symm e, mem_univ j⟩) (sub_self _))
  · rintro rfl
    exact prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (ht.ne (mem_erase.mp hj).1.symm)

def evaluate (x : Fin n → V) (z : K) : V := ∑ j, basis t j z • x j

theorem at_node (ht : Function.Injective t) (x : Fin n → V) (i : Fin n) :
    evaluate t x (t i) = basis t i (t i) • x i := by
  apply sum_eq_single_of_mem i (mem_univ _)
  intro j _ ne
  rw [not_ne_iff.mp (mt (node t ht j i).mp ne), zero_smul]

theorem cancel_top (e : Fin n → E) (he : ∑ j, e j = 0) (z : K) :
    z • evaluate t e z = ∑ j, basis t j z • (t j • e j) := by
  rw [evaluate, smul_sum, ← sub_eq_zero, ← sum_sub_distrib]
  have term (j : Fin n) : z • basis t j z • e j - basis t j z • t j • e j =
      (∏ i, (z - t i)) • e j := by
    rw [smul_comm (basis t j z) (t j), ← sub_smul, ← mul_smul, basis,
      mul_prod_erase univ (fun i => z - t i) (mem_univ j)]
  simp only [term, ← smul_sum, he, smul_zero]

variable (L : Submodule K (V × E × E))

def response (z : K) : Set V := {v | ∃ e, (v,e,z • e) ∈ L}

def pool : Set ((Fin n → V) × E) :=
  {p | ∃ e : Fin n → E, ∑ j, e j = p.2 ∧ ∀ j, (p.1 j, e j, t j • e j) ∈ L}

def nodes : Set (Fin n → V) := {x | ∀ j, x j ∈ response L (t j)}
def kernel : Set (Fin n → V) := {x | (x,0) ∈ pool t L}

def sections (S : Set K) : Set (Fin n → V) :=
  {x | ∀ z ∈ S, evaluate t x z ∈ response L z}

theorem projection : Prod.fst '' pool t L = nodes t L := by
  ext x
  constructor
  · rintro ⟨p,⟨e,_,he⟩,rfl⟩ j
    exact ⟨e j,he j⟩
  · intro hx
    change ∀ j, ∃ a, (x j,a,t j • a) ∈ L at hx
    choose e he using hx
    exact ⟨(x, ∑ j, e j),⟨e,rfl,he⟩,rfl⟩

theorem interpolate (S : Set K) : kernel t L ⊆ sections t L S := by
  rintro x ⟨e,he,h⟩ z _
  change ∑ j, e j = 0 at he
  refine ⟨evaluate t e z, ?_⟩
  have mem : ∑ j, basis t j z • (x j,e j,t j • e j) ∈ L :=
    L.sum_mem fun j _ => L.smul_mem _ (h j)
  rw [cancel_top t e he]
  convert mem using 1
  exact Prod.ext (by simp only [evaluate, Prod.fst_sum, Prod.smul_fst])
    (Prod.ext (by simp only [evaluate, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd])
      (by simp only [Prod.snd_sum, Prod.smul_snd]))

/-- Rank laws on the concrete pooled witnesses. The section rank is computed
in the displayed basis using descent for the chosen set of shifts. -/
structure Trial (K V E : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E] (n : ℕ) (r d h : ℝ) where
  shifts : Set K
  points : Fin n → K
  distinct : Function.Injective points
  inside : ∀ i, points i ∈ shifts
  label : Submodule K (V × E × E)
  rank : Set (Fin n → V) → ℝ
  total : Set ((Fin n → V) × E) → ℝ
  wire : Set E → ℝ
  mono : Monotone rank
  product : rank (nodes points label) = n * r
  descent : rank (sections points label shifts) = d
  proj : rank (Prod.fst '' pool points label) ≤ total (pool points label)
  nullity : total (pool points label) =
    rank (kernel points label) + wire (Prod.snd '' pool points label)
  size : wire (Prod.snd '' pool points label) ≤ h

theorem Trial.upper {r d h : ℝ} (T : Trial K V E n r d h) :
    d ≤ n * r := by
  rw [← T.descent, ← T.product]
  apply T.mono
  intro x hx i
  have p := hx (T.points i) (T.inside i)
  rw [at_node _ T.distinct] at p
  obtain ⟨e, he⟩ := p
  let a := basis T.points i (T.points i)
  have ha : a ≠ 0 := (node T.points T.distinct i i).mpr rfl
  refine ⟨a⁻¹ • e, ?_⟩
  have hl := T.label.smul_mem a⁻¹ he
  change (a⁻¹ • a • x i, a⁻¹ • e, a⁻¹ • T.points i • e) ∈ T.label at hl
  rw [inv_smul_smul₀ ha, smul_comm a⁻¹ (T.points i)] at hl
  exact hl

theorem Trial.bound {r d h : ℝ} (T : Trial K V E n r d h) :
    n * r - d ≤ h := by
  have p := T.proj
  rw [projection, T.product, T.nullity] at p
  have m := T.mono (interpolate T.points T.label T.shifts)
  rw [T.descent] at m
  linarith only [p,m,T.size]

#print axioms node
#print axioms at_node
#print axioms cancel_top
#print axioms projection
#print axioms interpolate
#print axioms Trial.upper
#print axioms Trial.bound

end Graviterra.QuantPolynomial
end
