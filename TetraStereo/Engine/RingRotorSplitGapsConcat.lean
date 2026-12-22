import TetraStereo.Engine.RingRotorSplitGapsTurn

/-! # The two integrated counts converge to the exact number of interior switches -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

open Inverse
open Response.Clock
variable {K : ℕ → Curve} {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {α l h z v : ℝ} {j k : ℕ} {f : ℝ → ℝ}

theorem concatenate (hp : ∀ n, 0 < L n) (hs : ∀ᶠ n in atTop, Admissible (K n))
    (A : Finset ℝ) (hl : l ≤ h)
    (ha : ∀ z ∈ A, z ∈ Ioo l h ∧ TurnNear K L z)
    (hq : ∀ z ∈ Icc l h, z ∉ A → QuietNear K L z) :
    Window K L l h A.card := by
  classical
  induction A using Finset.induction_on_min generalizing l with
  | h0 =>
    exact quiet_compact hp hs hl (fun z hz => hq z hz (Finset.notMem_empty z))
  | step z A hmin ih =>
    obtain ⟨⟨hz,hz'⟩,turn⟩ := ha z (Finset.mem_insert_self _ _)
    have mid : ∃ b : ℝ, z < b ∧ b ≤ h ∧ ∀ t ∈ A, b ≤ t := by
      by_cases hA : A.Nonempty
      · refine ⟨A.min' hA,hmin _ (A.min'_mem hA),?_,fun t ht => A.min'_le t ht⟩
        exact (ha _ (Finset.mem_insert_of_mem (A.min'_mem hA))).1.2.le
      · exact ⟨h,hz',le_rfl,fun t ht => (hA ⟨t,ht⟩).elim⟩
    obtain ⟨b,hzb,hbh,hb⟩ := mid
    obtain ⟨x,y,hlx,hxz,hzy,hyb,hxy⟩ := turn l b hz hzb
    have hyh := hyb.le.trans hbh
    have left : Window K L l x 0 := by
      refine quiet_compact hp hs hlx.le ?_
      intro t ht
      apply hq t ⟨ht.1,ht.2.trans (hxz.le.trans hz'.le)⟩
      rw [Finset.mem_insert]
      exact not_or.mpr ⟨(ht.2.trans_lt hxz).ne,fun hm => (ht.2.trans_lt hxz).not_ge (hmin t hm).le⟩
    have right : Window K L y h A.card := by
      refine ih hyh ?_ ?_
      · intro t ht
        have hu := ha t (Finset.mem_insert_of_mem ht)
        exact ⟨⟨hyb.trans_le (hb t ht),hu.1.2⟩,hu.2⟩
      · intro t ht hn
        exact hq t ⟨((hz.trans hzy).le.trans ht.1),ht.2⟩
          (fun hm => (Finset.mem_insert.mp hm).elim (hzy.trans_le ht.1).ne' hn)
    have hn : z ∉ A := fun hm => lt_irrefl _ (hmin _ hm)
    rw [Finset.card_insert_of_notMem hn,Nat.add_comm]
    exact (left.join hxy hp hs).join right hp hs

assert_kernel_only concatenate

end TetraStereo.Engine.RingSaddle.Profile.Block
