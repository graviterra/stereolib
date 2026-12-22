import TetraStereo.Engine.RingRotorSplitGapsSigned

/-! # Ordered convergence with simple roots, correct marks, and both integrated counts -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

open Inverse
open Response.Clock
variable {K : ℕ → Curve} {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {α l h z v : ℝ} {j k : ℕ} {f : ℝ → ℝ}

theorem ordered_roots (ha : 0 < α) (ht : Tracks f S L v) (hf : Continuous f)
    (hN : Long N L v) (A : Finset ℝ) (up : ℝ → Bool) (hl : l ≤ h)
    (ha' : ∀ z ∈ A, z ∈ Ioo l h ∧ SignedTurn f z (up z))
    (hq : ∀ z ∈ Icc l h, z ∉ A → SteadyAt f z) :
    Window (response ha S N) L l h A.card ∧
    ∃ R : ℕ → A → ℝ, (∀ i : A, Tendsto (fun n => R n i/L n) atTop (𝓝 (i:ℝ))) ∧
      ∀ᶠ n in atTop, StrictMono (R n) ∧
        roots (response ha S N n) (l*L n) (h*L n) = Set.range (R n) ∧
        ∀ i : A, SignedRoot (response ha S N n) (up i) (R n i) := by
  have hw := global_counts ha ht hf hN A hl
    (fun z hz => ⟨(ha' z hz).1,up z,(ha' z hz).2⟩) hq
  choose r hr hs using (fun i : A => (ha' i i.2).2.select ha ht hf hN)
  let R : ℕ → A → ℝ := fun n i => r i n
  have hv : ∀ᶠ n in atTop, ∀ i : A, SignedRoot (response ha S N n) (up i) (R n i) ∧
      R n i ∈ Icc (l*L n) (h*L n) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨hi,hj⟩ := (ha' i i.2).1
    filter_upwards [hs i,(hr i).eventually (lt_mem_nhds hi),
      (hr i).eventually (gt_mem_nhds hj)] with n he hx hy
    exact ⟨he,((lt_div_iff₀ (ht.scale n)).mp hx).le,((div_lt_iff₀ (ht.scale n)).mp hy).le⟩
  have hm : ∀ᶠ n in atTop, StrictMono (R n) := by
    have hh : ∀ᶠ n in atTop, ∀ i j : A, i < j → R n i < R n j := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i < j
      · filter_upwards [(hr i).eventually_lt (hr j) hij] with n hn
        exact fun _ => (div_lt_div_iff_of_pos_right (ht.scale n)).mp hn
      exact Eventually.of_forall fun _ h => (hij h).elim
    exact hh.mono fun _ hn _ _ h => hn _ _ h
  refine ⟨hw,R,hr,?_⟩
  filter_upwards [hw.count,hv,hm] with n hn hv' hm'
  refine ⟨hm',?_,fun i => (hv' i).1⟩
  symm
  apply Set.eq_of_subset_of_ncard_le _ _ hn.1
  · rintro _ ⟨i,rfl⟩
    exact ⟨(hv' i).2,(hv' i).1.1⟩
  rw [Set.ncard_range_of_injective hm'.injective,hn.2.1]
  simp

assert_kernel_only ordered_roots

end TetraStereo.Engine.RingSaddle.Profile.Block
