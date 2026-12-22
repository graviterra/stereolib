import TetraStereo.Engine.RingRotorSplitArcPatch

/-! # Two-anchor rotation and sign detection straight from the limiting records -/
set_option autoImplicit false
noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Spectral Spectral.Experiment Launch.FiniteShift Response.Clock
variable {ι : ℕ → Type} [∀ n, Fintype (ι n)]
    (E : (n : ℕ) → Experiment (ι n))
    {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ} {f : ℝ → ℝ}
    {α v U W T a b c p q r z : ℝ} {up : Bool}

/-- Along each sequence of clock approximations with the stated records, there
is an interval on which the endpoint disagreement asymptotically counts
every crossing. Every interior estimate uses the same two endpoint errors.
Spectral representations are supplied and their ranks are free to vary. -/
theorem SwitchTable.crossing (ht : SwitchTable up a b c p q r z)
    (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v) (ha : 0 < α)
    (hu : 0 < U) (hw : U < W) (hk : W < T)
    (hx : Records f 0 U a p) (hy : Records f U W b q) (hr : Records f W T c r)
    (hi : ∀ n x, (E n).info x = tail ha (S n) 0 (N n) (exp (-2*x))) :
    ∃ l e : ℝ, l < z ∧ z < e ∧
      Tendsto (fun n => (standard (ι n ⊕ ι n)).real
        ((E n).missed (l*L n) (e*L n) 0)) atTop (𝓝 0) ∧
      Tendsto (fun n => (E n).odds (l*L n) (e*L n)) atTop (𝓝 (1/2)) ∧
      ∃ C B : ℕ → ℝ, Tendsto (fun n => C n/L n) atTop (𝓝 z) ∧ Tendsto B atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ s ∈ Icc (l*L n) (e*L n),
          (E n).mse (l*L n) s (e*L n) (leftWeight (s-C n)) (rightWeight (s-C n)) ≤ B n := by
  obtain ⟨l,e,hl,he,d,hd,hp⟩ := ht.path h hf hN ha.le hu hw hk hx hy hr
  let P := switchPatch up (cut L v U) (cut L v W) (cut L v T) l e L
  let C := fun n => (P n).center α (S n)
  have x := hx.rates h hf le_rfl hu ha.le
  rw [cut_zero] at x
  have hz := ht.center x (hy.rates h hf hu.le hw ha.le) (cut L v T) l e
  have hv := (hp 1 one_pos).mono fun n hn => hn.1
  refine ⟨l,e,hl,he,missed_limit E h.large hl he hd ha h.start hi hv hz,?_⟩
  obtain ⟨h₁,h₂⟩ := margins h.large hl he hz
  have hx' : Tendsto (fun n => l*L n-C n) atTop atBot := by
    simpa only [Function.comp_def,neg_sub,C,P] using tendsto_neg_atTop_atBot.comp h₁
  have hy' : Tendsto (fun n => C n-e*L n) atTop atBot := by
    simpa only [Function.comp_def,neg_sub,C,P] using tendsto_neg_atTop_atBot.comp h₂
  let D := fun n => exp (-d*L n)^4
  have ht' : Tendsto D atTop (𝓝 0) := by simpa [D] using (decay hd h.large).pow 4
  have hm : ∀ᶠ n in atTop, Matches (tail ha (S n) 0 (N n)) up (C n)
      ((P n).level α (S n)) (l*L n) (e*L n) (D n) := by
    filter_upwards [hv,ht'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hh
    intro y hy
    exact hn.matching ha (h.start n) hh.le y ⟨hy.1,hy.2.trans (le_add_of_nonneg_right (by norm_num))⟩
  refine ⟨?_,C,_,hz,rotationError_limit hx' hy' ht',?_⟩
  · have hn := (tendsto_exp_atBot.comp hx').add (tendsto_exp_atBot.comp hy')
    have hd' := (Real.continuous_exp.continuousAt.tendsto.comp (ht'.const_mul 2)).sub_const 1
    have hu' := hn.add hd'
    simp only [Function.comp_def,add_zero,mul_zero,exp_zero,sub_self] at hu'
    have hc : Tendsto (fun n => (E n).covariance (l*L n) (e*L n)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu'
        (Eventually.of_forall fun n => ((E n).positive _ _).le) ?_
      filter_upwards [hm] with n hn
      have ho := mul_le_mul_of_nonneg_right (hl.trans he).le (h.scale n).le
      have hb := (abs_le.mp ((E n).certificate_covariance (fun y _ => hi n y) hn
        (left_mem_Icc.mpr ho) (right_mem_Icc.mpr ho))).2
      have hj := kernel_pair (l*L n-C n) (e*L n-C n)
      rw [neg_sub] at hj
      linarith only [hb,hj]
    have ht := (Real.continuous_arccos.continuousAt.tendsto.comp hc).div_const π
    rw [arccos_zero, show π/2/π = 1/2 by field_simp] at ht
    exact ht.congr fun n => ((E n).velocity_opposite _ _).symm
  · filter_upwards [hm] with n hn s hs
    exact (E n).rotation_mse (fun y _ => hi n y) hn hs

assert_kernel_only SwitchTable.crossing
end TetraStereo.Engine.RingSaddle.Profile.Block
