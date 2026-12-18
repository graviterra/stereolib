import TetraStereo.Combinatorics.UniversalMolClarParityReadout

/-! # Positive quadratic readouts have bounded sublevel sets -/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter Comparison
open scoped Classical Topology ComplexConjugate
noncomputable section

theorem bounded_sublevel {ι : Type*} [Fintype ι] [Nonempty ι] {f : Space ι → ℝ}
    (c : Continuous f) (p : ∀ z, z ≠ 0 → 0 < f z)
    (h : ∀ (r : ℝ) z, f (r • z) = r * r * f z) (C : ℝ) :
    ∃ M : ℝ, ∀ z, f z ≤ C → ∀ i, |z i| < M := by
  obtain ⟨x,u,t⟩ := (isCompact_sphere (0 : Space ι) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) c.continuousOn
  have d := p x (by intro e; simp [e] at u)
  refine ⟨|C| / f x + 1,fun z b i => ?_⟩
  rw [←Real.norm_eq_abs]
  apply lt_of_le_of_lt (norm_le_pi_norm z i)
  by_cases e : z = 0
  · rw [e,norm_zero]
    positivity
  let w := ‖z‖⁻¹ • z
  have m : w ∈ sphere (0 : Space ι) 1 := by
    rw [mem_sphere_zero_iff_norm]
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  have a : f x ≤ f w := t m
  have k := h ‖z‖ w
  rw [show ‖z‖ • w = z from smul_inv_smul₀ (norm_ne_zero_iff.mpr e) z] at k
  have low : ‖z‖ * ‖z‖ ≤ |C| / f x := by
    rw [le_div_iff₀ d]
    exact (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ ‖z‖ * ‖z‖)).trans
      (k.symm.le.trans (b.trans (le_abs_self _)))
  nlinarith [sq_nonneg (‖z‖ - 1/2)]

variable {D : Type*} [Fintype D]

theorem Readout.scale_real (q : Readout D) (r : ℝ) (a : D → ℂ) :
    q.read (r • a) = r * r * q.read a := by
  have e : r • a = (r : ℂ) • a := by
    funext i
    simp [Complex.real_smul]
  rw [e,q.scale,Complex.normSq_ofReal]

theorem Readout.bounded (q : Readout D) (r : D) (p : ∀ a, a ≠ 0 → 0 < q.read a)
    (C : ℝ) : ∃ M : ℝ, ∀ z, q.read (emit r z) ≤ C → ∀ i, |z i| < M := by
  letI : Nonempty (Axes r) := ⟨root r⟩
  apply bounded_sublevel (f := q.read ∘ emit r)
    (q.smooth.continuous.comp (emit_smooth r).continuous) _ _ C
  · intro z e
    exact p _ (fun u => e (emit_inj r (u.trans (map_zero _).symm)))
  · intro u z
    rw [Function.comp_apply,Function.comp_apply,map_smul,q.scale_real]

assert_kernel_only Readout.bounded
end
end TetraStereo.Clar.Parity
