import TetraStereo.Combinatorics.UniversalMolClarSixEightQubits

/-! # Extending a general configuration by one probe
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {J : Type*} {Z : J → ℂ} {z : ℂ}

def more (Z : J → ℂ) (z : ℂ) (i : Option J) : ℂ := i.elim z Z

theorem none_digit (Z : J → ℂ) (z : ℂ) (b : Bool) :
    digits (more Z z) (none,b) = if b then (z.im : ℂ) else (z.re : ℂ) := by
  cases b <;> rfl

variable [Fintype J]

theorem extend (g : General Z)
    (x : ¬Over (univ.image (digits Z)) (z.re : ℂ))
    (y : ¬Over (insert (z.re : ℂ) (univ.image (digits Z))) (z.im : ℂ)) :
    General (more Z z) := by
  have n : (z.im : ℂ) ≠ (z.re : ℂ) := fun t => y (over_mem (mem_insert.mpr (Or.inl t)))
  have a (b : Bool) : digits (more Z z) (none,b) ∉ univ.image (digits Z) := by
    cases b
    · exact fun e => x (over_mem e)
    exact fun e => y (over_mem (mem_insert_of_mem e))
  constructor
  · rintro ⟨_|i,b⟩ ⟨_|j,c⟩ e
    · cases b <;> cases c
      · rfl
      · exact (n e.symm).elim
      · exact (n e).elim
      rfl
    · exact (a b (mem_image.mpr ⟨(j,c),mem_univ _,e.symm⟩)).elim
    · exact (a c (mem_image.mpr ⟨(i,b),mem_univ _,e⟩)).elim
    have h : (i,b) = (j,c) := g.inj e
    cases h
    rfl
  apply ((g.ind.insert x).insert y).restrict
  intro w h
  obtain ⟨⟨_|i,b⟩,_,rfl⟩ := mem_image.mp h
  · cases b <;> simp [none_digit]
  exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ (i,b))))

assert_kernel_only extend
end
end TetraStereo.Clar.Six.Master
