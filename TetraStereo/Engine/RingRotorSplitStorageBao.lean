import TetraStereo.Engine.RingRotorSplitStorageSmall
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

open scoped NNReal
variable {ι : Type*} [Fintype ι] {K : NNReal} (S : Schedule ι)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Use any linearly equivalent complete norm for the small-step bound.
This permits the Euclidean Lipschitz constant without a dimension factor.
Only the two half kicks and drifts adjacent to the omitted frame need match. -/
theorem baoab (n : ℕ) (hm : S.Regular) (ha : ∀ k, S.a k ≠ 0)
    (e : X ≃L[ℝ] (ι → ℝ)) (h : ℝ) (hp : 0 < h)
    (h₁ : S.b n = h/2) (h₂ : S.a (n+1) = h/2)
    (F : X → X) (h₃ : ∀ x, S.after n (e x) = (h/2) • e (F x))
    (h₄ : ∀ x, S.before (n+1) (e x) = (h/2) • e (F x))
    (hf : LipschitzWith K F) (hk : h^2 * (K : ℝ) < 4)
    (I : Set ℕ) (hn : n ∉ I)
    (π ρ : Measure (Phase ι)) [IsProbabilityMeasure π] [IsProbabilityMeasure ρ] :
    Class ((S.population π).map (keep I)) ((S.population ρ).map (keep I)) := by
  have hg := (lipschitzWith_smul (h^2/2)).comp hf
  obtain ⟨hl,hb,ho⟩ := perturb (c := 2) hg (by
    rw [NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    nlinarith)
  let G := fun x : X => (2:ℝ) • x + (h^2/2) • F x
  have he : frame S n = e ∘ (G ∘ e.symm) := by
    funext y i
    obtain ⟨x,rfl⟩ := e.surjective y
    simp only [frame,h₁,h₂,h₃,h₄,Function.comp_apply,G,e.symm_apply_apply,
      map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_self (by positivity : h/2 ≠ 0)]
    ring
  have hL := e.lipschitz.comp (hl.comp e.symm.lipschitz)
  have hB := e.antilipschitz.comp (hb.comp e.symm.antilipschitz)
  have hO := e.surjective.comp (ho.comp e.symm.surjective)
  exact subset S n hm ha (by rw [he]; exact hL) (by rw [he]; exact hB)
    (by rw [he]; exact hO) I hn π ρ

/-- A zero intervening map is the opposite extreme. Even after finitely
many such losses, the same projected launch remains the statistic. -/
theorem resonance (E : Finset ℕ) (hm : S.Regular) (ha : ∀ k, S.a k ≠ 0)
    (hz : ∀ n ∈ E, ∀ x, frame S n x = 0)
    (π ρ : Measure (Phase ι)) [SFinite π] [SFinite ρ] :
    (missing S E π ≪ missing S E ρ ↔ S.population π ≪ S.population ρ) ∧
    (missing S E π ⟂ₘ missing S E ρ ↔ S.population π ⟂ₘ S.population ρ) := by
  have he (ν : Measure (Phase ι)) : reference S E ν = ν.map S.kept := by
    have hh : statistic S E = S.kept ∘ Prod.fst := by
      funext x i
      rw [statistic,residue,Finset.sum_eq_zero (fun j hj => by simp [term,hz j hj]),add_zero]
      rfl
    rw [reference,hh,← Measure.map_map (S.measurable_kept hm) measurable_fst,
      measurePreserving_fst.map_eq]
  rw [(S.ensemble hm π ρ).1,(S.ensemble hm π ρ).2,
    (erasures S E hm ha π ρ).1,(erasures S E hm ha π ρ).2,he,he]
  exact ⟨Iff.rfl,Iff.rfl⟩

assert_kernel_only baoab
assert_kernel_only resonance
end TetraStereo.Engine.RingSaddle.Split.Storage
