import TetraStereo.Combinatorics.UniversalMolClarSixPureLimits
import TetraStereo.Combinatorics.UniversalMolClarPhysicalAxis

/-! # A common natural grid point avoiding finite lists of hypersurfaces
-/
namespace TetraStereo.Clar.Six.Selection
open Finset MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section

variable {J K : Type*}

def place (t : J → ℕ) := fun i => (t i : ℂ)

theorem avoid [Finite J] (P : Poly J) (h : P ≠ 0) :
    ∃ t : J → ℕ, eval (place t) P ≠ 0 := by
  by_contra! n
  apply h
  let S (i : J) := (range (degreeOf i P + 1)).image (fun k : ℕ => (k : ℂ))
  apply eq_zero_of_eval_zero_at_prod_finset _ S
  · intro i
    rw [show S i = _ from rfl,card_image_of_injective _ Nat.cast_injective,card_range]
    exact Nat.lt_succ_self _
  intro x hx
  have v (i : J) : ∃ k : ℕ, (k : ℂ) = x i := by
    obtain ⟨k,_,e⟩ := mem_image.mp (hx i)
    exact ⟨k,e⟩
  choose t et using v
  rw [show x = place t from (funext et).symm,n]

theorem simultaneous [Finite J] (P : K → Poly J) (S : Finset K) :
    ∃ t : J → ℕ, ∀ i ∈ S, eval (place t) (P i) = 0 → P i = 0 := by
  let T := S.filter (fun i => P i ≠ 0)
  have h : ∏ i ∈ T, P i ≠ 0 := prod_ne_zero_iff.mpr fun _ u => (mem_filter.mp u).2
  obtain ⟨t,a⟩ := avoid _ h
  rw [map_prod] at a
  exact ⟨t,fun i m e => by_contra fun g =>
    a (prod_eq_zero (mem_filter.mpr ⟨m,g⟩) e)⟩

theorem separate [Finite J] (P : K → Poly J) (S : Finset K) :
    ∃ t : J → ℕ, ∀ i ∈ S, ∀ j ∈ S,
      eval (place t) (P i) = eval (place t) (P j) → P i = P j := by
  obtain ⟨t,h⟩ := simultaneous (fun a : K × K => P a.1 - P a.2) (S ×ˢ S)
  refine ⟨t,fun i u j v e => sub_eq_zero.mp (h (i,j) (mem_product.mpr ⟨u,v⟩) ?_)⟩
  exact (map_sub _ _ _).trans (sub_eq_zero.mpr e)

assert_kernel_only simultaneous
assert_kernel_only separate
end
end TetraStereo.Clar.Six.Selection
