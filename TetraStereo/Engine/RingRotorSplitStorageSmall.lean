import TetraStereo.Engine.RingRotorSplitStorageOne
import Mathlib.Topology.MetricSpace.Contracting

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

open scoped NNReal
variable {ι : Type*} [Fintype ι] {K : NNReal}

theorem perturb {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {c : ℝ} {F : X → X} (hf : LipschitzWith K F)
    (hk : (K : ℝ) < c) :
    LipschitzWith (‖c‖₊ + K) (fun x => c • x + F x) ∧
    AntilipschitzWith (‖c‖₊ - K)⁻¹ (fun x => c • x + F x) ∧
    Function.Surjective (fun x => c • x + F x) := by
  have hc : 0 < c := lt_of_le_of_lt K.coe_nonneg hk
  have hlt : K < ‖c‖₊ := by
    rwa [← NNReal.coe_lt_coe,coe_nnnorm,Real.norm_of_nonneg hc.le]
  have hl : AntilipschitzWith ‖c‖₊⁻¹ (fun x : X => c • x) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,NNReal.coe_inv,coe_nnnorm,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hc.ne')]
  refine ⟨(lipschitzWith_smul c).add hf,?_,?_⟩
  · simpa only [inv_inv] using hl.add_lipschitzWith hf (by rwa [inv_inv])
  · intro y
    let g := fun x => c⁻¹ • (y - F x)
    have hg : ContractingWith (‖c‖₊⁻¹ * K) g := by
      refine ⟨by rw [inv_mul_lt_iff₀ (lt_of_le_of_lt (zero_le _) hlt),mul_one]; exact hlt,?_⟩
      have hy : LipschitzWith K (fun x => y - F x) := by
        simpa using (LipschitzWith.const y).sub hf
      simpa only [nnnorm_inv,Function.comp_def] using (lipschitzWith_smul c⁻¹).comp hy
    let x := ContractingWith.fixedPoint g hg
    have he : c⁻¹ • (y - F x) = x := hg.fixedPoint_isFixedPt
    refine ⟨x,?_⟩
    have hm := congrArg (fun a => c • a) he
    simp only [smul_inv_smul₀ hc.ne'] at hm
    exact (eq_sub_iff_add_eq.mp hm.symm)

theorem weak_force (S : Schedule ι) (n : ℕ) (hm : S.Regular) (ha : ∀ k, S.a k ≠ 0)
    (hf : LipschitzWith K (fun q => S.after n q + S.before (n+1) q))
    (hk : |S.a (n+1)| * (K : ℝ) < 1 + S.a (n+1)/S.b n)
    (I : Set ℕ) (hn : n ∉ I)
    (π ρ : Measure (Phase ι)) [IsProbabilityMeasure π] [IsProbabilityMeasure ρ] :
    Class ((S.population π).map (keep I)) ((S.population ρ).map (keep I)) := by
  have h := (lipschitzWith_smul (S.a (n+1))).comp hf
  obtain ⟨hl,hb,ho⟩ := perturb (c := 1 + S.a (n+1)/S.b n) h
    (by simpa [Real.norm_eq_abs] using hk)
  exact subset S n hm ha hl hb ho I hn π ρ

assert_kernel_only perturb
assert_kernel_only weak_force
end TetraStereo.Engine.RingSaddle.Split.Storage
