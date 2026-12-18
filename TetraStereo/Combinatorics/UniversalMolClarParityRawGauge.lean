import TetraStereo.Combinatorics.UniversalMolClarParityMaximal

/-! # Analytic phase coordinates without division

Multiplying the coefficients by the conjugate anchor produces a
real nonnegative anchor. This coordinate map is globally analytic
and hits every point with strictly positive anchor.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter Comparison MeasureTheory
open scoped Classical Topology ComplexConjugate ContDiff
noncomputable section
variable {D : Type*} {r : D}

def rawGauge (r : D) (a : D → ℂ) := slice r (conj (a r) • a)

theorem emit_rawGauge (r : D) (a : D → ℂ) : emit r (rawGauge r a) = conj (a r) • a := by
  apply emit_slice
  rw [Pi.smul_apply,smul_eq_mul,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_im]

theorem root_rawGauge (r : D) (a : D → ℂ) : rawGauge r a (root r) = Complex.normSq (a r) := by
  change (conj (a r) * a r).re = _
  rw [←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]

theorem hit_rawGauge {y : Space (Axes r)} (p : 0 < y (root r)) :
    ∃ a, rawGauge r a = y := by
  let u := Real.sqrt (y (root r))
  have up : 0 < u := Real.sqrt_pos.mpr p
  have un := Complex.ofReal_ne_zero.mpr up.ne'
  have us : (y (root r) : ℂ) = (u : ℂ) * u := by
    rw [←Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt p.le).symm
  let a := (u : ℂ)⁻¹ • emit r y
  have ar : a r = u := by
    unfold a
    rw [Pi.smul_apply,smul_eq_mul,emit_root,us,inv_mul_cancel_left₀ un]
  refine ⟨a,emit_inj r ?_⟩
  rw [emit_rawGauge,ar,Complex.conj_ofReal]
  exact smul_inv_smul₀ un _

variable [Fintype D]

theorem rawGauge_analytic (r : D) : ContDiff ℝ ω (rawGauge r) := by
  have c : ContDiff ℝ ω (fun a : D → ℂ => conj (a r) • a) :=
    (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ r)).smul contDiff_id
  refine contDiff_pi.mpr fun i => ?_
  cases i with
  | inl j => exact Complex.reCLM.contDiff.comp ((contDiff_apply ℝ ℂ j).comp c)
  | inr j => exact Complex.imCLM.contDiff.comp ((contDiff_apply ℝ ℂ j.val).comp c)

theorem positive_witness {ι : Type*} [Fintype ι] {g : Space ι → ℝ} (c : ContDiff ℝ ω g)
    (w : ∃ x, g x ≠ 0) : ∃ y ∈ positive ι, g y ≠ 0 := by
  obtain ⟨x,h⟩ := w
  have dense := Measure.dense_of_ae (analytic_null Measure.addHaar c h)
  obtain ⟨y,n,p⟩ := dense.exists_mem_open (positive_open ι) ⟨fun _ => 1, fun _ => zero_lt_one⟩
  exact ⟨y,p,n⟩

assert_kernel_only rawGauge_analytic
assert_kernel_only hit_rawGauge
end
end TetraStereo.Clar.Parity
