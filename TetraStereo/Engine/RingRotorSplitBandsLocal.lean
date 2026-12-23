import TetraStereo.Engine.RingRotorSplitRecordsChain

/-! # Local estimates in arbitrary precision on a fixed interval of scaled levels -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock

variable {K : ℕ → Curve} {L r C M : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {f : ℝ → ℝ} {z l h α v a b d : ℝ} {up : Bool}

structure Band (K : ℕ → Curve) (L C M : ℕ → ℝ) (up : Bool) (l z h : ℝ) : Prop where
  lo : l < z
  hi : z < h
  top : Tendsto L atTop atTop
  center : Tendsto (fun n => C n / L n) atTop (𝓝 z)
  source : ∀ᶠ n in atTop, Source (K n)
  compare : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    Matches (K n) up (C n) (M n) (l*L n) (h*L n+2) ε

theorem SignedTurn.band (hs : SignedTurn f z up) (ha : 0 < α)
    (ht : Tracks f S L v) (hf : Continuous f) (hN : Long N L v) :
    ∃ l h C M, Band (response ha S N) L C M up l z h := by
  obtain ⟨U,W,T,a,b,c,p,q,r,hu,hw,hk,hx,hy,hz,hs⟩ := hs
  obtain ⟨j,k,hj,hk',d,hd,hh⟩ := hs.path ht hf hN ha.le hu hw hk hx hy hz
  have h₁ := hx.rates ht hf le_rfl hu ha.le
  rw [cut_zero] at h₁
  let P := switchPatch up (cut L v U) (cut L v W) (cut L v T) j k L
  refine ⟨j,k,fun n => (P n).center α (S n),fun n => (P n).level α (S n),hj,hk',
    ht.large,hs.center h₁ (hy.rates ht hf hu.le hw ha.le) (cut L v T) j k,
    (first_covered hN).mono fun n hn => (regular ha (S n) hn).1,?_⟩
  intro ε he
  have h₄ : Tendsto (fun n => (exp (-d*L n))^4) atTop (𝓝 0) := by
    simpa using (decay hd ht.large).pow 4
  filter_upwards [hh 1 one_pos,h₄.eventually (gt_mem_nhds (lt_min he
    (by norm_num : (0:ℝ)<1/2)))] with n hn hh'
  obtain ⟨hε,hs'⟩ := lt_min_iff.mp hh'
  exact fun x hx => (hn.1.matching ha (ht.start n) hs'.le x hx).trans hε.le

theorem Band.trim (H : Band K L C M up l z h) (hl : l ≤ a) (ha : a < z)
    (hb : z < b) (hh : b ≤ h) : Band K L C M up a z b := by
  refine ⟨ha,hb,H.top,H.center,H.source,fun ε he => ?_⟩
  filter_upwards [H.compare ε he,H.top.eventually (eventually_gt_atTop 0)] with n hn hp
  exact fun x hx => hn x ⟨(mul_le_mul_of_nonneg_right hl hp.le).trans hx.1,
    hx.2.trans (add_le_add (mul_le_mul_of_nonneg_right hh hp.le) le_rfl)⟩

theorem Band.margins (H : Band K L C M up l z h) (s t : ℝ) :
    ∀ᶠ n in atTop, l*L n ≤ C n+s ∧ C n+t ≤ h*L n := by
  obtain ⟨h₁,h₂⟩ := Block.margins H.top H.lo H.hi H.center
  filter_upwards [h₁.eventually (eventually_ge_atTop (-s)),h₂.eventually (eventually_ge_atTop t)]
    with n hl hh
  constructor <;> linarith

assert_kernel_only SignedTurn.band
assert_kernel_only Band.margins
end TetraStereo.Engine.RingSaddle.Profile.Block
