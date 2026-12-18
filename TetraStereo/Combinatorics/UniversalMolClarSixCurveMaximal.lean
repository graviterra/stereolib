import TetraStereo.Combinatorics.UniversalMolClarSixCurveImage

/-! # Integral coefficients suffice in a maximal matrix pencil
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]

def combine (F G : V →ₗ[ℂ] W) (r s : ℕ) := (r : ℂ) • F + (s : ℂ) • G

theorem maximum (F G : V →ₗ[ℂ] W) :
    ∃ r s : ℕ, 0 < r ∧ ∀ i j : ℕ, 0 < i → dim (combine F G i j) ≤ dim (combine F G r s) := by
  let R := (Finset.range (Module.finrank ℂ V+1)).filter fun n =>
    ∃ i j, 0 < i ∧ dim (combine F G i j) = n
  have m (i j : ℕ) (p : 0 < i) : dim (combine F G i j) ∈ R :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (finrank_range_le _)),i,j,p,rfl⟩
  obtain ⟨k,h,u⟩ := exists_max_image R (fun i => i) ⟨_,m 1 0 one_pos⟩
  obtain ⟨r,s,p,rfl⟩ := (mem_filter.mp h).2
  exact ⟨r,s,p,fun i j e => u _ (m i j e)⟩

theorem good_pencil (F G : V →ₗ[ℂ] W) :
    ∃ r s : ℕ, 0 < r ∧ ∀ y, combine F G r s y = 0 →
      G y ∈ LinearMap.range (combine F G r s) := by
  obtain ⟨r,s,p,h⟩ := maximum F G
  refine ⟨r,s,p,?_⟩
  intro y m
  by_contra e
  obtain ⟨t,n,k⟩ := rise _ _ m e
  apply k.not_ge
  have f : (t : ℂ) • combine F G r s + G = combine F G (t*r) (t*s+1) := by
    simp only [combine,Nat.cast_add,Nat.cast_mul,Nat.cast_one,smul_add,mul_smul,add_smul,
      one_smul,add_assoc]
  rw [f]
  exact h _ _ (Nat.mul_pos n p)

assert_kernel_only good_pencil
end
end TetraStereo.Clar.Six.Curve
