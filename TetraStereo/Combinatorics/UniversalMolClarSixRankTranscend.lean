import TetraStereo.Combinatorics.UniversalMolClarSixRankDerive

/-! # Partial differentiation on a transcendence basis
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open IntermediateField AdjoinSimple
open scoped IntermediateField.algebraAdjoinAdjoin

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
  {x : E}

theorem enlarge (t : Transcendental F x) :
    ∃ S : Set E, Transcendental (IntermediateField.adjoin F S) x ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin F S)⟮x⟯ E := by
  have h : AlgebraicIndepOn F id ({x} : Set E) :=
    (algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set E))).mpr t
  obtain ⟨B,m,b⟩ := exists_isTranscendenceBasis_superset h
  let i : B := ⟨x,m rfl⟩
  let A : Set B := {i}ᶜ
  let S := Subtype.val '' A
  have v := b.1.transcendental_adjoin (show i ∉ A from fun a => a rfl)
  refine ⟨S,v.extendScalars _,?_⟩
  have e : insert x S = Set.range (Subtype.val : B → E) := by
    ext y
    constructor
    · rintro (rfl|⟨a,_,rfl⟩)
      · exact ⟨i,rfl⟩
      · exact ⟨a,rfl⟩
    rintro ⟨a,rfl⟩
    by_cases z : a = i
    · exact Or.inl (by rw [z])
    exact Or.inr ⟨a,z,rfl⟩
  change Algebra.IsAlgebraic ((IntermediateField.adjoin F S)⟮x⟯.restrictScalars F) E
  rw [restrictScalars_adjoin,Set.union_singleton,adjoin_insert_adjoin,e]
  exact b.isAlgebraic_field

theorem partial_derivative [CharZero E] (t : Transcendental F x) :
    ∃ D : Differential E, D.deriv x = 1 ∧ ∀ a : F, D.deriv (algebraMap F E a) = 0 := by
  obtain ⟨S,u,v⟩ := enlarge F t
  let K := IntermediateField.adjoin F S
  obtain ⟨G,d,c⟩ := simple_differential u
  letI : Differential K⟮x⟯ := G
  obtain ⟨D,h⟩ := extend K⟮x⟯ (E := E)
  refine ⟨D,?_,fun a => ?_⟩
  · have e := h (gen K x)
    rw [show Differential.deriv (gen K x) = 1 from d,map_one] at e
    exact e
  have e := h (algebraMap K K⟮x⟯ (algebraMap F K a))
  rw [c (algebraMap F K a),map_zero] at e
  exact e

theorem moving {S : Finset ℂ} {a : ℂ} (t : ¬ Frame.Over S a) :
    ∃ D : Differential ℂ, D.deriv a = 1 ∧ ∀ x ∈ S, D.deriv x = 0 := by
  have r : Transcendental (Frame.rational S) a := t
  obtain ⟨D,v,h⟩ := partial_derivative (IntermediateField.adjoin ℚ (S : Set ℂ))
    (r.extendScalars _)
  exact ⟨D,v,fun x m => h ⟨x,IntermediateField.subset_adjoin _ _ m⟩⟩

assert_kernel_only moving
end
end TetraStereo.Clar.Six.Rank
