import TetraStereo.Gaussian.TensorWindow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! Quantitative form of common-side rigidity. -/
noncomputable section
open Module Submodule MeasureTheory TensorProduct
namespace GaussianNoise.TensorWindow

variable {K V Ω : Type*} [Field K] [AddCommGroup V] [Module K V]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem increment [FiniteDimensional K V] (P Q R : Ω → Submodule K V)
    (hp : Integrable (fun w => rank (P w ⊔ Q w)) μ)
    (ht : Integrable (fun w => rank (P w ⊔ Q w ⊔ R w)) μ)
    (S : Set Ω) (hs : MeasurableSet S) (esc : ∀ w ∈ S, ¬ R w ≤ P w ⊔ Q w) :
    μ.real S ≤ (∫ w, rank (P w ⊔ Q w ⊔ R w) ∂μ) - ∫ w, rank (P w ⊔ Q w) ∂μ := by
  rw [← integral_sub ht hp, ← integral_indicator_one hs]
  have hi : Integrable (fun w => rank (P w ⊔ Q w ⊔ R w) - rank (P w ⊔ Q w)) μ :=
    ht.sub hp
  apply integral_mono ((integrable_const _).indicator hs) hi
  intro w
  by_cases h : w ∈ S
  · rw [Set.indicator_of_mem h]
    have l : P w ⊔ Q w < P w ⊔ Q w ⊔ R w :=
      lt_of_le_not_ge le_sup_left (fun e => esc w h (le_sup_right.trans e))
    have t := Submodule.finrank_lt_finrank_of_lt l
    change (1:ℝ) ≤ _
    apply le_sub_iff_add_le.mpr
    rw [add_comm]
    unfold rank
    exact_mod_cast Nat.succ_le_of_lt t
  · rw [Set.indicator_of_notMem h]
    apply sub_nonneg.mpr
    unfold rank
    exact Nat.cast_le.mpr (Submodule.finrank_mono (le_sup_left : P w ⊔ Q w ≤ P w ⊔ Q w ⊔ R w))

/-- The two events in the one-draw space can be disjoint. -/
theorem cross_cost [FiniteDimensional K (V ⊗[K] V)]
    (A B C : Ω → Submodule K V) (S U : Set Ω)
    (hs : MeasurableSet S) (hu : MeasurableSet U)
    (left : ∀ u ∈ S, ¬ C u ≤ A u) (right : ∀ v ∈ U, ¬ C v ≤ B v)
    (P Q R : Ω × Ω → Submodule K (V ⊗[K] V))
    (hp : Integrable (fun w => rank (P w ⊔ Q w)) (μ.prod μ))
    (ht : Integrable (fun w => rank (P w ⊔ Q w ⊔ R w)) (μ.prod μ))
    (window : ∀ u ∈ S, ∀ v ∈ U, P (u,v) ≤ rectangle (A u) ⊤ ∧
       Q (u,v) ≤ rectangle ⊤ (B v) ∧ rectangle (C u) (C v) ≤ R (u,v)) :
    μ.real S * μ.real U ≤ (∫ w, rank (P w ⊔ Q w ⊔ R w) ∂μ.prod μ) -
      ∫ w, rank (P w ⊔ Q w) ∂μ.prod μ := by
  have m : (μ.prod μ).real (S ×ˢ U) = μ.real S * μ.real U := by
    simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rw [← m]
  apply increment P Q R hp ht _ (hs.prod hu)
  rintro ⟨u,v⟩ ⟨us,vu⟩ le
  obtain ⟨hP,hQ,hR⟩ := window u us v vu
  exact escape_rectangles (A u) ⊤ (C u) ⊤ (B v) (C v) (left u us) (right v vu)
    (hR.trans (le.trans (sup_le_sup hP hQ)))

theorem stable_side {a b ε : ℝ} (hn : 0 ≤ ε) (gain : a*b ≤ ε^2) :
    a ≤ ε ∨ b ≤ ε := by
  by_contra! h
  nlinarith [h.1, h.2]

#print axioms increment
#print axioms cross_cost
#print axioms stable_side
end GaussianNoise.TensorWindow
