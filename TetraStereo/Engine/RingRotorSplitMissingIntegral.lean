import TetraStereo.Engine.RingRotorSplitMissingMesh

/-! # Gaussian law of the deterministic Wiener integral for smooth kernels -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Missing

open Wiener Filter Topology Real Set
namespace OU
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
    {B : ℝ → Ω → ℝ} {t : ℝ}

def weighted (B : ℝ → Ω → ℝ) (g : ℝ → ℝ) (t : ℝ) (n k : ℕ) (ω : Ω) :=
  sumNoise g (fun s => B s ω) t n k

omit m in
theorem weighted_step (B : ℝ → Ω → ℝ) (g : ℝ → ℝ) (t : ℝ) (n k : ℕ) :
    weighted B g t n (k+1) = weighted B g t n k +
      ((g (tick t n (k+1)) * ·) ∘ (fun ω => B (tick t n (k+1)) ω - B (tick t n k) ω)) := by
  funext ω
  simp [weighted,sumNoise,Finset.sum_range_succ]

theorem weighted_known (H : Process μ ℱ B) (ht : 0 ≤ t) (g : ℝ → ℝ) (n k : ℕ) :
    Measurable[ℱ (tick t n k)] (weighted B g t n k) := by
  induction k with
  | zero =>
    rw [show weighted B g t n 0 = (fun _ => 0) by funext; simp [weighted,sumNoise]]
    exact measurable_const
  | succ k ih =>
    have hs := ℱ.mono (tick_mono ht n (Nat.le_succ k))
    have hu := H.adapted _ (tick_nonneg ht n k)
    have hv := H.adapted _ (tick_nonneg ht n (k+1))
    rw [weighted_step]
    exact (ih.mono hs le_rfl).add ((hv.sub (hu.mono hs le_rfl)).const_mul _)

theorem integral_known (H : Process μ ℱ B) (ht : 0 ≤ t) {F f : ℝ → ℝ}
    (hd : ∀ s, HasDerivAt F (f s) s) (hf : Continuous f) :
    Measurable[ℱ t] (fun ω => integrate F f (fun s => B s ω) t) := by
  have he (n : ℕ) := weighted_known H ht F n (n+1)
  simp only [tick_last] at he
  have hl : Tendsto (fun n => weighted B F t n (n+1)) atTop
      (𝓝 (fun ω => integrate F f (fun s => B s ω) t)) :=
    tendsto_pi_nhds.mpr fun ω => sumNoise_limit ht hd hf (H.continuous ω) (H.start ω)
  letI : MeasurableSpace Ω := ℱ t
  exact measurable_of_tendsto_metrizable he hl

variable [IsProbabilityMeasure μ]

theorem weighted_law (H : Process μ ℱ B) (ht : 0 ≤ t) (g : ℝ → ℝ) (n k : ℕ) :
    μ.map (weighted B g t n k) = gaussianReal 0 (sumVar g t n k).toNNReal := by
  induction k with
  | zero =>
    rw [show weighted B g t n 0 = (fun _ => 0) by funext; simp [weighted,sumNoise]]
    simp [sumVar,gaussianReal_zero_var]
  | succ k ih =>
    have hu := tick_nonneg ht n k
    have huv := tick_mono ht n (Nat.le_succ k)
    let u := tick t n k
    let v := tick t n (k+1)
    let D := fun ω => B v ω - B u ω
    let f := (g v * ·)
    have hf : Measurable f := measurable_id'.const_mul _
    have hi : IndepFun (weighted B g t n k) (f ∘ D) μ := (H.independent u v hu huv _ (weighted_known H ht g n k)).comp measurable_id hf
    have hd : μ.map (f ∘ D) =
        gaussianReal 0 ((v - u) * g v ^ 2).toNNReal := by
      rw [← Measure.map_map hf ((H.meas (hu.trans huv)).sub (H.meas hu))]
      unfold f
      rw [H.increments _ _ hu huv, gaussianReal_map_const_mul, mul_zero,
        Real.toNNReal_mul (sub_nonneg.mpr huv), mul_comm]
      congr 2
      exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
    have hs : 0 ≤ sumVar g t n k := Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (tick_mono ht n (Nat.le_succ i))) (sq_nonneg _)
    rw [weighted_step]
    change μ.map (weighted B g t n k + f ∘ D) = _
    rw [gaussianReal_add_gaussianReal_of_indepFun hi ih hd,
      zero_add,← Real.toNNReal_add hs (mul_nonneg (sub_nonneg.mpr huv) (sq_nonneg _)),
      sumVar, sumVar, Finset.sum_range_succ]

theorem limit_law {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {v : ℕ → ℝ} {w : ℝ}
    (hm : ∀ n, Measurable (X n)) (hy : Measurable Y)
    (hl : ∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (hd : ∀ n, μ.map (X n) = gaussianReal 0 (v n).toNNReal)
    (hv : Tendsto v atTop (𝓝 w)) : μ.map Y = gaussianReal 0 w.toNNReal := by
  apply Measure.ext_of_charFun
  funext z
  let f := fun x : ℝ => Complex.exp ((z:ℂ)*x*Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  have ht : Tendsto (fun n => charFun (μ.map (X n)) z) atTop (𝓝 (charFun (μ.map Y) z)) := by
    simp only [charFun_apply_real]
    change Tendsto (fun n => ∫ x, f x ∂μ.map (X n)) atTop (𝓝 (∫ x, f x ∂μ.map Y))
    simp only [integral_map (hm _).aemeasurable hf.aestronglyMeasurable,
      integral_map hy.aemeasurable hf.aestronglyMeasurable]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => (hf.measurable.comp (hm n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun y => by
        unfold f
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · exact ae_of_all _ fun y => hf.continuousAt.tendsto.comp (hl y)
  simp_rw [hd] at ht
  have hc : Continuous (fun x : ℝ => charFun (gaussianReal 0 x.toNNReal) z) := by
    simp_rw [charFun_gaussianReal]
    fun_prop
  exact tendsto_nhds_unique ht (hc.continuousAt.tendsto.comp hv)

theorem integral_law (H : Process μ ℱ B) (ht : 0 ≤ t) {F f : ℝ → ℝ}
    (hd : ∀ s, HasDerivAt F (f s) s) (hf : Continuous f) :
    μ.map (fun ω => integrate F f (fun s => B s ω) t) =
      gaussianReal 0 (∫ x in (0:ℝ)..t, F x ^ 2).toNNReal := by
  refine limit_law (X := fun n => weighted B F t n (n+1))
    (fun n => (weighted_known H ht F n (n+1)).mono (ℱ.le _) le_rfl)
    ((integral_known H ht hd hf).mono (ℱ.le _) le_rfl)
    (fun ω => sumNoise_limit ht hd hf (H.continuous ω) (H.start ω))
    (fun n => weighted_law H ht F n (n+1)) (sumVar_limit ht ?_)
  exact continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)

assert_kernel_only integral_known
assert_kernel_only integral_law
end OU
end TetraStereo.Engine.RingSaddle.Missing
