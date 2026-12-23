import TetraStereo.Engine.RingRotorSplitBiasNewRMerge

/-! # Selecting the actual half-response root as the canonical center -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Spectral Spectral.Experiment Response.Clock
variable {L C : ℕ → ℝ} {l r z d : ℝ}

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : (n:ℕ) → Measure (Ω n)}
    (E : (n:ℕ) → ScoreCurve (μ n)) {R : ℕ → ℝ} {up : Bool}
    {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ} {f : ℝ → ℝ}
    {α v a b : ℝ}

theorem SignedTurn.uniform_core (ha : 0 < α) (h : Tracks f S L v) (hf : Continuous f)
    (hN : Long N L v) (ht' : SignedTurn f z up)
    (hi : ∀ᶠ n in atTop, (E n).K = tail ha (S n) 0 (N n))
    (ha' : a < z) (hb' : z < b)
    (hz : Tendsto (fun n => R n/L n) atTop (𝓝 z))
    (hs : ∀ᶠ n in atTop, slope (response ha S N n) (R n) = 1/2) :
    ∃ l e : ℝ, a < l ∧ l < z ∧ z < e ∧ e < b ∧
      Tendsto (fun n => (E n).risk (l*L n) (e*L n) (R n)) atTop (𝓝 0) := by
  obtain ⟨U,W,T,x,y,c,p,q,r,hu,hw,hk,hx,hy,hr,ht⟩ := ht'
  obtain ⟨j,k,hj,hk',d,hd,hp⟩ := ht.path h hf hN ha.le hu hw hk hx hy hr
  obtain ⟨l,hl,hl'⟩ := exists_between (max_lt ha' hj)
  obtain ⟨e,he,he'⟩ := exists_between (lt_min hb' hk')
  let P := switchPatch up (cut L v U) (cut L v W) (cut L v T) j k L
  let C := fun n => (P n).center α (S n)
  have x' := hx.rates h hf le_rfl hu ha.le
  rw [cut_zero] at x'
  have hc := ht.center x' (hy.rates h hf hu.le hw ha.le) (cut L v T) j k
  let D := fun n => exp (-d*L n)
  have hD : Tendsto D atTop (𝓝 0) := decay hd h.large
  have h₄ : Tendsto (fun n => D n ^ 4) atTop (𝓝 0) := by simpa using hD.pow 4
  have hv := (hp 1 one_pos).mono fun n hn => hn.1
  have hm : ∀ᶠ n in atTop, Matches (E n).K up (C n)
      ((P n).level α (S n)) (l*L n) (e*L n) (D n^4) := by
    filter_upwards [hv,hi,h₄.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hh hh'
    rw [hh]
    intro t hy
    exact hn.matching ha (h.start n) hh'.le t
      ⟨(mul_le_mul_of_nonneg_right (max_lt_iff.mp hl).2.le (h.scale n).le).trans hy.1,
       hy.2.trans ((mul_le_mul_of_nonneg_right (lt_min_iff.mp he').2.le (h.scale n).le).trans
        (le_add_of_nonneg_right (by norm_num)))⟩
  refine ⟨l,e,(max_lt_iff.mp hl).1,hl',he,(lt_min_iff.mp he').1,
    recentered_limit E (uniform_error_limit E hd h.large hl' he hc hm) ?_⟩
  have ht' : Tendsto (fun n => tolerance (D n)) atTop (𝓝 0) := by
    simpa [tolerance,D] using hD.const_mul (loss 1 + loss 2)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => 4*tolerance (D n)) atTop (𝓝 0) by simpa [D] using ht'.const_mul 4)
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hv,hs,first_covered hN,hD.eventually (gt_mem_nhds one_pos),
    h₄.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    ht'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)),
    hz.eventually (Ioo_mem_nhds hj hk')] with n hn hs' hf' hv' h₄' h₅' hR
  obtain ⟨u,_,_,_,hu',heq⟩ := (hn.matching ha (h.start n) h₄'.le).half
    (regular ha _ hf').1 (exp_pos _) hv'.le h₅'.le hn.lo hn.hi
  have hru := heq (R n) ⟨((lt_div_iff₀ (h.scale n)).mp hR.1).le,
    ((div_lt_iff₀ (h.scale n)).mp hR.2).le⟩ hs'
  rw [Function.comp_apply,hru]
  exact hu'

assert_kernel_only SignedTurn.uniform_core
end TetraStereo.Engine.RingSaddle.Profile.Block
