import TetraStereo.Engine.RingRotorSplitBandsPlateaus

/-! # One common positive radius for all the limiting turns on a compact interval -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock

variable {K : ℕ → Curve} {L r C M : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {f : ℝ → ℝ} {z l h α v a b d : ℝ} {up : Bool}

variable {A : Finset ℝ} {u : ℝ → Bool}

structure Spacing (A : Finset ℝ) (a b δ : ℝ) : Prop where
  positive : 0 < δ
  inside : ∀ i : A, a < (i:ℝ)-δ ∧ (i:ℝ)+δ < b
  separated : ∀ i j : A, i < j → (i:ℝ)+δ < (j:ℝ)-δ

theorem spaced (ha : ∀ i : A, (i:ℝ) ∈ Ioo a b) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, Spacing A a b δ := by
  have hi : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i : A, a < (i:ℝ)-δ ∧ (i:ℝ)+δ < b := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr (ha i).1)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr (ha i).2))] with δ h₁ h₂
    exact ⟨by linarith,by linarith⟩
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j : A, i < j → (i:ℝ)+δ < (j:ℝ)-δ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : (i:ℝ) < j
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos (sub_pos.mpr he)))]
        with δ hδ
      exact fun _ => by linarith
    exact Eventually.of_forall fun _ h => (he h).elim
  filter_upwards [self_mem_nhdsWithin,hi,hs] with δ hδ hi' hs'
  exact ⟨hδ,hi',hs'⟩

theorem common_radius (ha : 0 < α) (ht : Tracks f S L v) (hf : Continuous f)
    (hN : Long N L v) (hr : ∀ i : A, (i:ℝ) ∈ Ioo a b ∧ SignedTurn f i (u i)) :
    ∃ δ : ℝ, Spacing A a b δ ∧ ∀ i : A, ∃ C M,
      Band (response ha S N) L C M (u i) ((i:ℝ)-δ) i ((i:ℝ)+δ) := by
  have hh : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i : A, ∃ C M,
      Band (response ha S N) L C M (u i) ((i:ℝ)-δ) i ((i:ℝ)+δ) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨l,h,C,M,H⟩ := (hr i).2.band ha ht hf hN
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr H.lo)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr H.hi))] with δ hδ h₁ h₂
    change 0 < δ at hδ
    exact ⟨C,M,H.trim (by linarith) (by linarith) (by linarith) (by linarith)⟩
  exact ((spaced fun i => (hr i).1).and hh).exists

assert_kernel_only common_radius
end TetraStereo.Engine.RingSaddle.Profile.Block
