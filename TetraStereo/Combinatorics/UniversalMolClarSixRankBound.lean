import TetraStereo.Combinatorics.UniversalMolClarSixRankBasis

/-! # A characteristic-zero differential rank bound for finite presentations
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Frame Module

variable {I : Type*} [Fintype I] {B S : Finset ℂ}

def entries (x : I → ℂ) : Finset ℂ := univ.image x

theorem entry (x : I → ℂ) (i : I) : x i ∈ entries x := mem_image_of_mem _ (mem_univ _)

theorem bound (x : I → ℂ) (A : Submodule ℂ (I → ℂ)) (h : Indep B) (c : Covers B S)
    (l : ∀ D : Differential ℂ, (∀ a ∈ S, D.deriv a = 0) → (D.deriv ∘ x) ∈ A) :
    ∃ U, Covers U (S ∪ entries x) ∧ U.card ≤ B.card + finrank ℂ A := by
  obtain ⟨U,u,b,t,p⟩ := augment h c (entries x)
  let H := U \ B
  have m (i : H) : ∃ D : Differential ℂ, D.deriv (i:ℂ) = 1 ∧
      ∀ a ∈ S ∪ U.erase i.val, D.deriv a = 0 := moving (p _ i.property)
  choose D v w using m
  have e (i : H) : ∃ j, x j = i.val := by
    obtain ⟨r,s⟩ := mem_sdiff.mp i.property
    obtain ⟨j,_,k⟩ := mem_image.mp ((mem_union.mp (t r)).resolve_left s)
    exact ⟨j,k⟩
  choose j f using e
  let g (i : H) : A := ⟨(D i).deriv ∘ x,l _ (fun a r => w i a (mem_union_left _ r))⟩
  have k : LinearIndependent ℂ g := by
    apply Fintype.linearIndependent_iff.mpr
    intro a r i
    have q := congrArg (fun z : A => (z : I → ℂ) (j i)) r
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Submodule.coe_zero,Pi.zero_apply,g,Function.comp_apply,f] at q
    rw [sum_eq_single i] at q
    · simpa [v] using q
    · intro y _ n
      have z : (i:ℂ) ∈ U.erase y.val := mem_erase.mpr
        ⟨fun d => n (Subtype.ext d.symm),(mem_sdiff.mp i.property).1⟩
      rw [w _ _ (mem_union_right _ z),mul_zero]
    simp
  have r : H.card ≤ finrank ℂ A := by simpa using k.fintype_card_le_finrank
  rw [show H = U \ B from rfl,card_sdiff_of_subset b] at r
  exact ⟨U,u,by omega⟩

assert_kernel_only bound
end
end TetraStereo.Clar.Six.Rank
