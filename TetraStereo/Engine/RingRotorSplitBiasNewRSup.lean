import TetraStereo.Engine.RingRotorSplitBiasNewRGrid

/-! # Uniform mean-square approximation from a pointwise bound and increment estimates -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.Uniform

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}
  {l r B : ℝ}

open Mesh

def worst (X : ℝ → Ω → ℝ) (l r : ℝ) (ω : Ω) :=
  ⨆ t ∈ Icc l r, ENNReal.ofReal (X t ω ^ 2)

theorem Band.reached (h : Band μ X l r B) (ω : Ω) (x : ℝ≥0∞)
    (hx : x < worst X l r ω) :
    ∀ᶠ n in atTop, ∃ i ≤ n+1, x < ENNReal.ofReal (X (node l r n i) ω ^ 2) := by
  obtain ⟨t,ht⟩ := lt_iSup_iff.mp hx
  obtain ⟨hm,hx'⟩ := lt_iSup_iff.mp ht
  rcases hm.1.eq_or_lt with hs|hs
  · exact Eventually.of_forall fun n => ⟨0,Nat.zero_le _,by rwa [first,hs]⟩
  rcases hm.2.eq_or_lt with ht|ht
  · exact Eventually.of_forall fun n => ⟨n+1,le_rfl,by rwa [last,← ht]⟩
  exact enters (show t ∈ Ioo l r from ⟨hs,ht⟩)
    ((ENNReal.continuous_ofReal.comp ((h.paths ω).pow 2)).continuousAt.eventually (lt_mem_nhds hx'))

theorem Band.worst_ae (h : Band μ X l r B) (hl : l < r) :
    AEMeasurable (worst X l r) μ := by
  have hm (n : ℕ) (i : Fin (n+2)) : node l r n i ∈ Icc l r :=
    ⟨by simpa using (Mesh.mono hl n).monotone (Nat.zero_le i.val),
      by simpa using (Mesh.mono hl n).monotone (show i.val ≤ n+1 by omega)⟩
  have he : worst X l r = fun ω => ⨆ n : ℕ, ⨆ i : Fin (n+2),
      ENNReal.ofReal (X (node l r n i) ω ^ 2) := by
    funext ω
    apply le_antisymm
    · by_contra! hh
      obtain ⟨n,i,hi,he⟩ := (h.reached ω _ hh).exists
      refine (not_lt_of_ge ?_) he
      refine le_iSup_of_le n (le_iSup_of_le (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (n+2)) ?_)
      exact le_rfl
    exact iSup_le fun n => iSup_le fun i => le_iSup_of_le _ (le_iSup_of_le (hm n i) le_rfl)
  rw [he]
  exact AEMeasurable.iSup fun n => AEMeasurable.iSup fun i =>
    (h.paid _ (hm n i)).aemeasurable.ennreal_ofReal

theorem Band.uniform (h : Band μ X l r B) (hl : l < r) :
    (∫⁻ ω, worst X l r ω ∂μ) ≤ ENNReal.ofReal (B+4*√B*(r-l)) := by
  let f (n : ℕ) (ω : Ω) := ENNReal.ofReal (charge X l r n ω)
  have hm (n) : AEMeasurable (f n) μ := (h.grid hl n).1.aemeasurable.ennreal_ofReal
  have hp (n) : (∫⁻ ω, f n ω ∂μ) ≤ ENNReal.ofReal (B+4*√B*(r-l)) := by
    have hn : ∀ᵐ ω ∂μ, 0 ≤ charge X l r n ω :=
      Eventually.of_forall fun ω => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact (ofReal_integral_eq_lintegral_ofReal (h.grid hl n).1 hn).symm.le.trans
      (ENNReal.ofReal_le_ofReal (h.grid hl n).2)
  refine le_trans (lintegral_mono ?_) ((lintegral_liminf_le' hm).trans
    (liminf_le_of_le (by isBoundedDefault) (fun b hb => by obtain ⟨n,hn⟩ := hb.exists; exact hn.trans (hp n))))
  intro ω
  refine (le_liminf_iff).mpr fun x hx => ?_
  filter_upwards [h.reached ω _ hx] with n hn
  obtain ⟨j,hj,he⟩ := hn
  exact he.trans_le (ENNReal.ofReal_le_ofReal (node_charge X l r n ω hj))

assert_kernel_only Band.worst_ae
assert_kernel_only Band.uniform
end TetraStereo.Engine.RingSaddle.Spectral.Uniform
