import TetraStereo.Engine.RingRotorSplitBandsPassage

/-! # The full response band is excluded uniformly on compact sets away from switches -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock

variable {K : ℕ → Curve} {L r C M : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {f : ℝ → ℝ} {z l h α v a b d : ℝ} {up : Bool}

theorem SteadyAt.excludes (hr : SteadyAt f z) (ha : 0 < α)
    (ht : Tracks f S L v) (hf : Continuous f) (hN : Long N L v) (hd : 0 < d) :
    ∃ U : Set ℝ, z ∈ U ∧ IsOpen U ∧ ∀ᶠ n in atTop, ∀ y ∈ U,
      slope (response ha S N n) (y*L n) ∉ Icc d (1-d) := by
  obtain ⟨high,U,T,a,b,p,q,hu,hk,hx,hy,hs⟩ := hr
  have x := hx.rates ht hf le_rfl hu ha.le
  rw [cut_zero] at x
  obtain ⟨j,k,hj,hk',hh⟩ := hs.fast ht.large x (hy.rates ht hf hu.le hk ha.le)
  obtain ⟨e,he,he'⟩ := hh d
  refine ⟨Ioo j k,⟨hj,hk'⟩,isOpen_Ioo,?_⟩
  filter_upwards [cut_order ht le_rfl hu,cut_order ht hu.le hk,
    cut_covers hN (hu.trans hk).le,first_covered hN,he',
    (decay he ht.large).eventually (gt_mem_nhds (show 0 < d^2/2 by positivity))]
    with n h₁ h₂ h₃ h₄ h₅ h₆
  rw [cut_zero] at h₁
  intro y hy' hmem
  have hp := plateau high ha (ht.start n) h₁ h₂ h₃ hd
    (mul_le_mul_of_nonneg_right hy'.1.le (ht.scale n).le)
    (add_le_add (mul_le_mul_of_nonneg_right hy'.2.le (ht.scale n).le) le_rfl) (h₅.trans_lt h₆)
  exact (hp.excludes (regular ha _ h₄).2).elim (not_lt.mpr hmem.1) (not_lt.mpr hmem.2)

theorem compact_excludes (ha : 0 < α) (ht : Tracks f S L v) (hf : Continuous f)
    (hN : Long N L v) (hd : 0 < d) {X : Set ℝ} (hc : IsCompact X)
    (hr : ∀ z ∈ X, SteadyAt f z) :
    ∀ᶠ n in atTop, ∀ y ∈ X, slope (response ha S N n) (y*L n) ∉ Icc d (1-d) := by
  choose U hu ho he using fun z : X => (hr z z.2).excludes ha ht hf hN hd
  have cov : X ⊆ ⋃ i, U i := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hu _⟩
  obtain ⟨A,hA⟩ := hc.elim_finite_subcover U ho cov
  have hh := (eventually_all_finite A.finite_toSet).mpr (fun i _ => he i)
  filter_upwards [hh] with n hn
  intro y hy
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hA hy)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact hn z i y hi

assert_kernel_only compact_excludes
end TetraStereo.Engine.RingSaddle.Profile.Block
