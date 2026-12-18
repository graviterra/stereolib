import TetraStereo.Combinatorics.UniversalMolClarSixDoubleStage

/-! # Recovering the indexed deletions of an actual set of readings
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {n : ℕ} {a : Bool} {D T : Finset ℂ} {x y : ℂ}

theorem retained (V D T : Finset ℂ) (x y : ℂ) :
    list (D ∩ V) (T.filter fun z => root z ∈ V) (decide (x ∈ V)) (decide (y ∈ V)) x y =
      list D T true true x y ∩ V := by
  have u (z : ℂ) : z ∈ (T.filter fun i => root i ∈ V).image root ↔
      z ∈ T.image root ∧ z ∈ V := by
    constructor
    · intro h
      obtain ⟨i,m,rfl⟩ := mem_image.mp h
      exact ⟨mem_image_of_mem _ (mem_filter.mp m).1,(mem_filter.mp m).2⟩
    rintro ⟨h,v⟩
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (mem_filter.mpr ⟨m,v⟩)
  ext z
  by_cases h : x ∈ V <;> by_cases j : y ∈ V <;>
    simp [list,addIf,h,j,u] <;> grind

theorem Stage.level (p : Stage n a D T allCases x y) (b : Above (list D T true true x y))
    (e : (list D T true true x y).card = n+T.card) :
    Level n a (list D T true true x y) := by
  refine ⟨b,?_⟩
  intro V v l h m
  have f := (retained V D T x y).trans (inter_eq_right.mpr v)
  have g := list_le (D ∩ V) (T.filter fun z => root z ∈ V)
    (decide (x ∈ V)) (decide (y ∈ V)) x y
  rw [f] at g
  rw [←f]
  exact p.atList inter_subset_left (filter_subset _ _) trivial (by omega)

assert_kernel_only Stage.level
end
end TetraStereo.Clar.Six.Double
