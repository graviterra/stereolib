import TetraStereo.Engine.RingRotorSplitKineticStream

/-! # Exact product law for the rescaled increments on an equally spaced Brownian grid -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace TetraStereo.Engine.RingSaddle.Wiener
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ mΩ} {ν : Measure Ω}
  [IsProbabilityMeasure ν] {B : ℝ → Ω → ℝ}

theorem Process.grid_law (H : Process ν ℱ B) (m : ℕ) (hm : 0 < m) :
    ν.map (fun ω (i : Fin m) => √(m:ℝ) *
      (B (((i:ℕ)+1:ℝ)/m) ω - B ((i:ℝ)/m) ω)) =
    Measure.pi (fun _ : Fin m => Launch.normal) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let a : Fin m → ℝ := fun i => (i:ℝ)/m
  let b : Fin m → ℝ := fun i => ((i:ℝ)+1)/m
  let D := fun (i : Fin m) ω => √(m:ℝ)*(B (b i) ω-B (a i) ω)
  have ha (i) : 0 ≤ a i := by unfold a; positivity
  have hb (i) : a i ≤ b i := div_le_div_of_nonneg_right (by linarith) hm'.le
  have hc (i) := (ha i).trans (hb i)
  have hd (i) : Measurable (D i) :=
    ((H.meas (hc i)).sub (H.meas (ha i))).const_mul _
  have he (i) : ν.map (D i) = Launch.normal := by
    change ν.map ((fun x : ℝ => √(m:ℝ)*x) ∘ (fun ω => B (b i) ω - B (a i) ω)) = _
    rw [← Measure.map_map (by fun_prop) ((H.meas (hc i)).sub (H.meas (ha i))),
      H.increments _ _ (ha i) (hb i), show b i - a i = 1/(m:ℝ) by unfold a b; ring]
    simpa [sqrt_div (show (0:ℝ) ≤ 1 by norm_num)] using
      Kinetic.standard (show 0 < 1/(m:ℝ) by positivity)
  have hi : iIndepFun D ν := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro I A
    induction I using Finset.induction_on_max with
    | h0 => simp
    | step j I hj ih =>
      intro hA
      have hj' : j ∉ I := fun h => (hj j h).false
      have hI (i) (hi : i ∈ I) := hA i (Finset.mem_insert_of_mem hi)
      let X : Ω → I → ℝ := fun ω i => D i ω
      let U := Set.univ.pi fun i : I => A i
      have hu : MeasurableSet U := MeasurableSet.univ_pi fun i => hI i i.property
      have hx : Measurable[ℱ (a j)] X := by
        have hX (i : I) : Measurable[ℱ (a j)] (D i) := by
          have hle : b i ≤ a j := div_le_div_of_nonneg_right
            (by exact_mod_cast (show i.val.val+1 ≤ j.val from hj i i.property)) hm'.le
          exact (((H.adapted _ (hc i)).mono (ℱ.mono hle) le_rfl).sub
            ((H.adapted _ (ha i)).mono (ℱ.mono ((hb i).trans hle)) le_rfl)).const_mul _
        letI := ℱ (a j)
        exact measurable_pi_lambda _ hX
      have hInd : IndepFun X (D j) ν :=
        (Missing.OU.independent_inc H (ha j) (hb j) hx).comp measurable_id
          (measurable_id.const_mul _)
      have hv := hInd.measure_inter_preimage_eq_mul U (A j) hu (hA j (by simp))
      have heq : X ⁻¹' U = ⋂ i ∈ I, D i ⁻¹' A i := by
        ext ω
        simp [U,X,Set.mem_pi]
      rw [heq, ih hI] at hv
      rw [Finset.prod_insert hj',mul_comm,← hv]
      congr 1
      ext ω
      simp [and_comm]
  have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hd i).aemeasurable)).mp hi
  simp_rw [he] at h
  exact h

assert_kernel_only Process.grid_law
end TetraStereo.Engine.RingSaddle.Wiener
