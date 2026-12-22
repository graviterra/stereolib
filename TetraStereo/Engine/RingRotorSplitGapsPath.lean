import TetraStereo.Engine.RingRotorSplitGapsExtrema
import TetraStereo.Engine.RingRotorSplitResponseLimit

/-! # Local transition and plateau certificates for convergent clock families -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

open Response.Clock
variable {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
  {α v U T a p ε : ℝ}

variable {W b c q r z : ℝ} {up : Bool} {N : ℕ → Option ℕ}

theorem cut_zero (L : ℕ → ℝ) (v : ℝ) : cut L v 0 = fun _ => 0 := by
  funext n
  simp [cut]

theorem cut_covers (hN : Long N L v) (ht : 0 ≤ T) :
    ∀ᶠ n in atTop, covers (cut L v T n) (N n) := by
  filter_upwards [hN T ht] with n hn
  intro m hm
  rw [hm] at hn
  exact Nat.le_of_lt hn

theorem SwitchTable.path (ht : SwitchTable up a b c p q r z)
    (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v) (ha : 0 ≤ α)
    (hu : 0 < U) (hw : U < W) (hk : W < T)
    (hx : Records f 0 U a p) (hy : Records f U W b q) (hr : Records f W T c r) :
    ∃ l e : ℝ, l < z ∧ z < e ∧ ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      (switchPatch up (cut L v U) (cut L v W) (cut L v T) l e L n).Valid
        α (S n) (N n) ((exp (-d*L n))^4) ∧
      Cell α (S n) (N n) (l*L n) (e*L n) 1 δ := by
  have x := hx.rates h hf le_rfl hu ha
  rw [cut_zero] at x
  have hW := (hu.trans hw).le
  obtain ⟨l,e,hl,he,d,hd,hh⟩ := ht.cell h.large x (hy.rates h hf hu.le hw ha)
    (hr.rates h hf hW hk ha)
  refine ⟨l,e,hl,he,d,hd,fun δ hδ => ?_⟩
  filter_upwards [cut_order h le_rfl hu,cut_order h hu.le hw,cut_order h hW hk,
    cut_covers hN (hW.trans hk.le),hh δ hδ] with n h₁ h₂ h₃ h₄ h₅
  rw [cut_zero] at h₁
  exact h₅ (N n) ⟨h₁,h₂,h₃,h₄⟩

theorem SteadyTable.path (ht : SteadyTable up a b p q z)
    (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v) (ha : 0 ≤ α)
    (hu : 0 < U) (hk : U < T)
    (hx : Records f 0 U a p) (hy : Records f U T b q) :
    ∃ l e : ℝ, l < z ∧ z < e ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      Cell α (S n) (N n) (l*L n) (e*L n) 0 δ := by
  have x := hx.rates h hf le_rfl hu ha
  rw [cut_zero] at x
  obtain ⟨l,e,hl,he,hh⟩ := ht.cell h.large x (hy.rates h hf hu.le hk ha)
  refine ⟨l,e,hl,he,fun δ hδ => ?_⟩
  filter_upwards [cut_order h le_rfl hu,cut_order h hu.le hk,
    cut_covers hN (hu.trans hk).le,hh δ hδ] with n h₁ h₂ h₃ h₄
  rw [cut_zero] at h₁
  exact h₄ (N n) h₁ h₂ h₃

assert_kernel_only SwitchTable.path
assert_kernel_only SteadyTable.path

end TetraStereo.Engine.RingSaddle.Profile.Block
