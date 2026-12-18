import TetraStereo.Combinatorics.UniversalMolClarSixRankGrowth

/-! # The four-row product Jacobian and its kernel
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Frame Module

abbrev Panel (I : Type*) := Fin 4 × I → ℂ

variable {I : Type*} (F : (I → ℂ) →ₗ[ℂ] ℂ[X]) (x : Panel I)

def row (i : Fin 4) : Panel I →ₗ[ℂ] ℂ[X] where
  toFun t := F (fun j => t (i,j))
  map_add' _ _ := F.map_add _ _
  map_smul' _ _ := F.map_smul _ _

def jac : Panel I →ₗ[ℂ] ℂ[X] where
  toFun t := row F 0 t * row F 3 x + row F 3 t * row F 0 x -
    (row F 1 t * row F 2 x + row F 2 t * row F 1 x)
  map_add' _ _ := by simp only [map_add];ring
  map_smul' _ _ := by simp only [map_smul,smul_mul_assoc,smul_sub,smul_add,RingHom.id_apply]

def singleRow (i : Fin 4) (a : I → ℂ) : Panel I := fun t => if t.1 = i then a t.2 else 0

theorem single_eval (i j : Fin 4) (a : I → ℂ) :
    row F i (singleRow j a) = if i = j then F a else 0 := by
  change F (fun k => if i = j then a k else 0) = _
  by_cases e : i = j
  · simp [e]
  simp only [e,if_false]
  exact F.map_zero

theorem jac_covers (L : ℂ[X]) (a : L ∈ LinearMap.range F) :
    L*row F 0 x ∈ LinearMap.range (jac F x) ∧
    L*row F 1 x ∈ LinearMap.range (jac F x) ∧
    L*row F 2 x ∈ LinearMap.range (jac F x) ∧
    L*row F 3 x ∈ LinearMap.range (jac F x) := by
  obtain ⟨y,rfl⟩ := a
  refine ⟨⟨singleRow 3 y,?_⟩,⟨singleRow 2 (-y),?_⟩,
    ⟨singleRow 1 (-y),?_⟩,⟨singleRow 0 y,?_⟩⟩ <;>
    simp [jac,single_eval]

variable {F x}

theorem jac_bound {H : Type*} [Fintype H] [Fintype I] (i : Function.Injective F)
    (s : Sparse H (LinearMap.range F))
    (f : Free (row F 0 x) (row F 1 x)) (g : Free (row F 0 x) (row F 2 x))
    (e : row F 0 x * row F 3 x = row F 1 x * row F 2 x) :
    4 * finrank ℂ (LinearMap.ker (jac F x)) ≤ 7 * Fintype.card I := by
  have a := growth f g e s (LinearMap.mem_range_self F _) (LinearMap.mem_range_self F _)
    (LinearMap.mem_range_self F _) (LinearMap.mem_range_self F _) (jac_covers F x)
  have b := LinearMap.finrank_range_add_finrank_ker (jac F x)
  rw [LinearMap.finrank_range_of_inj i,finrank_pi] at a
  rw [finrank_pi,Fintype.card_prod,Fintype.card_fin] at b
  omega

assert_kernel_only jac_bound
end
end TetraStereo.Clar.Six.Rank
