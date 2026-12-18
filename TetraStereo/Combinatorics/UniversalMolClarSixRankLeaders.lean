import TetraStereo.Combinatorics.UniversalMolClarSixRankExpansion

/-! # The distinct attainable leading degrees count dimension
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Module

theorem independent {I : Type*} (p : I → ℂ[X]) (h : ∀ i, p i ≠ 0)
    (u : Function.Injective (fun i => (p i).natDegree)) :
    LinearIndependent ℂ p := by
  apply linearIndependent_iff'.mpr
  intro S g e i m
  by_contra n
  let D := S.filter (fun j => g j ≠ 0)
  obtain ⟨j,w,q⟩ := D.exists_max_image (fun j => (p j).natDegree)
    ⟨i,mem_filter.mpr ⟨m,n⟩⟩
  have r := congrArg (fun P : ℂ[X] => P.coeff (p j).natDegree) e
  dsimp only at r
  rw [finset_sum_coeff,sum_eq_single j,coeff_smul,coeff_zero] at r
  · exact mul_ne_zero (mem_filter.mp w).2 (leadingCoeff_ne_zero.mpr (h j)) r
  · intro k b d
    by_cases t : g k = 0
    · simp [t]
    have y : (p k).natDegree < (p j).natDegree :=
      lt_of_le_of_ne (q _ (mem_filter.mpr ⟨b,t⟩)) (fun l => d (u l))
    rw [coeff_smul,coeff_eq_zero_of_natDegree_lt y,smul_zero]
  exact fun l => (l (mem_filter.mp w).1).elim

def leads (A : Submodule ℂ ℂ[X]) : Set ℕ := {k | ∃ p ∈ A, p ≠ 0 ∧ p.natDegree = k}

variable (A : Submodule ℂ ℂ[X])

theorem echelon : ∃ p : leads A → A, LinearIndependent ℂ p := by
  choose g m h d using (fun k : leads A => k.property)
  let f : leads A → A := fun k => ⟨g k,m k⟩
  refine ⟨f,LinearIndependent.of_comp A.subtype ?_⟩
  exact independent g h (fun _ _ e => Subtype.ext ((d _).symm.trans (e.trans (d _))))

def readLead : A →ₗ[ℂ] (leads A → ℂ) where
  toFun p k := (p : ℂ[X]).coeff k.val
  map_add' _ _ := funext (fun _ => coeff_add ..)
  map_smul' _ _ := funext (fun _ => coeff_smul ..)

theorem readLead_injective : Function.Injective (readLead A) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro p e
  apply Subtype.ext
  change (p : ℂ[X]) = 0
  by_contra r
  let k : leads A := ⟨_,p.val,p.property,r,rfl⟩
  exact leadingCoeff_ne_zero.mpr r (congrFun e k)

theorem leading_degrees [FiniteDimensional ℂ A] :
    ∃ T : Finset ℕ, T.card = finrank ℂ A ∧ (T : Set ℕ) = leads A := by
  obtain ⟨p,h⟩ := echelon A
  have u : (leads A).Finite := Set.finite_coe_iff.mp h.finite
  letI := u.fintype
  have v := LinearMap.finrank_le_finrank_of_injective (readLead_injective A)
  rw [finrank_pi] at v
  exact ⟨u.toFinset,by simpa using le_antisymm h.fintype_card_le_finrank v,u.coe_toFinset⟩

assert_kernel_only leading_degrees
end
end TetraStereo.Clar.Six.Rank
