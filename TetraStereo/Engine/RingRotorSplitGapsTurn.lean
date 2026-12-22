import TetraStereo.Engine.RingRotorSplitGapsCompact

/-! # A transition certificate can be restricted to arbitrarily small fixed neighborhoods -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

open Inverse
open Response.Clock
variable {K : ℕ → Curve} {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {α l h z v : ℝ} {j k : ℕ} {f : ℝ → ℝ}

def TurnNear (K : ℕ → Curve) (L : ℕ → ℝ) (z : ℝ) :=
  ∀ a b : ℝ, a < z → z < b → ∃ x y, a < x ∧ x < z ∧ z < y ∧ y < b ∧ Window K L x y 1

theorem bound_mono {i j t : ℕ} {A : ℕ → ℝ} {M : Option ℕ}
    (ha : 0 < α) (hi : Cuts i j t M) (up : Bool) {a b : ℝ} (hl : l ≤ a) (hh : b ≤ h) :
    bound up α A i j t a b ≤ bound up α A i j t l h := by
  have hd := direct_pos ha.le A hi.left
  have hd' := direct_pos ha.le A hi.mid
  have hd'' := direct_pos ha.le A hi.right
  have hr := resistance_pos A hi.left
  have hr' := resistance_pos A hi.mid
  have hr'' := resistance_pos A hi.right
  cases up <;> simp only [bound,error,Bool.false_eq_true,↓reduceIte] <;> gcongr

theorem turn_near {u w t : ℕ → ℕ} {up : Bool} {d : ℝ}
    (ha : 0 < α) (ht : Tracks f S L v) (hN : Long N L v)
    (hl : l < z) (hh : z < h) (hd : 0 < d)
    (hv : ∀ᶠ n in atTop, (switchPatch up u w t l h L n).Valid α (S n) (N n) ((exp (-d*L n))^4))
    (hc : Tendsto (fun n => (switchPatch up u w t l h L n).center α (S n) / L n)
      atTop (𝓝 z)) :
    TurnNear (response ha S N) L z := by
  intro a b h₁ h₂
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt hl h₁)
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hh h₂)
  obtain ⟨hxl,hxa⟩ := max_lt_iff.mp hx
  obtain ⟨hyh,hyb⟩ := lt_min_iff.mp hy'
  refine ⟨x,y,hxa,hx',hy,hyb,window_of_cells ha ht hN (hx'.trans hy).le ?_⟩
  intro δ hδ
  obtain ⟨h₃,h₄⟩ := margins ht.large hx' hy hc
  have he := decay hd ht.large
  have hs : Tendsto (fun n => (exp (-d*L n))^4) atTop (𝓝 0) := by simpa using he.pow 4
  have hm := (scaled_loss hd ht.large x y).add (logistic_ends ht.large hx' hy hc)
  have hv' : Tendsto (fun n => tolerance (exp (-d*L n))) atTop (𝓝 0) := by
    simpa [tolerance] using he.const_mul (loss 1+loss 2)
  rw [add_zero] at hm
  filter_upwards [hv,h₃.eventually (eventually_ge_atTop 1),
    h₄.eventually (eventually_ge_atTop 1),he.eventually (gt_mem_nhds zero_lt_one),
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hv'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)),
    hm.eventually (gt_mem_nhds hδ)] with n hp h1 h2 he' hs' hv'' hm'
  have hpn : (switchPatch up u w t x y L n).Valid α (S n) (N n) ((exp (-d*L n))^4) := by
    refine ⟨hp.order,le_sub_comm.mp h1,?_,?_⟩
    · rw [add_comm]; exact le_sub_iff_add_le.mp h2
    · exact (bound_mono ha hp.order up (mul_le_mul_of_nonneg_right hxl.le (ht.scale n).le)
        (add_le_add (mul_le_mul_of_nonneg_right hyh.le (ht.scale n).le) le_rfl)).trans hp.small
  exact Or.inr ⟨rfl,_,_,rfl,rfl,exp_pos _,he'.le,hs'.le,hv''.le,hpn,hm'.le⟩

assert_kernel_only turn_near

end TetraStereo.Engine.RingSaddle.Profile.Block
