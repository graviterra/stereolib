import TetraStereo.Engine.RingRotorSplitAngularSingle

/-! # The intrinsic angular integral converges to half the number of turns -/
set_option autoImplicit false
noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock
variable {K : ℕ → Curve} {L C : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {α l h z v δ : ℝ} {f : ℝ → ℝ}

theorem lengthLimit.join {i j : ℕ} (x : lengthLimit K L l z i) (y : lengthLimit K L z h j)
    (hs : ∀ᶠ n in atTop, Admissible (K n)) : lengthLimit K L l h (i+j) := by
  unfold lengthLimit at *
  rw [Nat.cast_add,add_div]
  refine (x.add y).congr' ?_
  filter_upwards [hs] with n hn
  exact intervalIntegral.integral_add_adjacent_intervals
    ((angular_cont hn).intervalIntegrable _ _) ((angular_cont hn).intervalIntegrable _ _)

theorem angular_global (ha' : 0 < α) (ht : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (A : Finset ℝ) (hl : l ≤ h) (ha : ∀ z ∈ A, z ∈ Ioo l h ∧ TurnAt f z)
    (hq : ∀ z ∈ Icc l h, z ∉ A → SteadyAt f z) :
    lengthLimit (response ha' S N) L l h A.card := by
  have hs := (first_covered hN).mono fun n hn => (regular ha' (S n) hn).2
  classical
  induction A using Finset.induction_on_min generalizing l with
  | h0 =>
    exact quiet_length ha' ht hf hN hl (fun z hz => hq z hz (Finset.notMem_empty z))
  | step z A hmin ih =>
    obtain ⟨⟨hz,hz'⟩,turn⟩ := ha z (Finset.mem_insert_self _ _)
    have mid : ∃ b : ℝ, z < b ∧ b ≤ h ∧ ∀ t ∈ A, b ≤ t := by
      by_cases hA : A.Nonempty
      · refine ⟨A.min' hA,hmin _ (A.min'_mem hA),?_,fun t ht => A.min'_le t ht⟩
        exact (ha _ (Finset.mem_insert_of_mem (A.min'_mem hA))).1.2.le
      · exact ⟨h,hz',le_rfl,fun t ht => (hA ⟨t,ht⟩).elim⟩
    obtain ⟨b,hzb,hbh,hb⟩ := mid
    obtain ⟨x,y,hlx,hxz,hzy,hyb,hxy⟩ := turn.length ha' ht hf hN hz hzb
    have hyh := hyb.le.trans hbh
    have left : lengthLimit (response ha' S N) L l x 0 := by
      refine quiet_length ha' ht hf hN hlx.le ?_
      intro t ht
      apply hq t ⟨ht.1,ht.2.trans (hxz.le.trans hz'.le)⟩
      rw [Finset.mem_insert]
      exact not_or.mpr ⟨(ht.2.trans_lt hxz).ne,fun hm => (ht.2.trans_lt hxz).not_ge (hmin t hm).le⟩
    have right : lengthLimit (response ha' S N) L y h A.card := by
      refine ih hyh ?_ ?_
      · intro t ht
        have hu := ha t (Finset.mem_insert_of_mem ht)
        exact ⟨⟨hyb.trans_le (hb t ht),hu.1.2⟩,hu.2⟩
      · intro t ht hn
        exact hq t ⟨((hz.trans hzy).le.trans ht.1),ht.2⟩
          (fun hm => (Finset.mem_insert.mp hm).elim (hzy.trans_le ht.1).ne' hn)
    have hn : z ∉ A := fun hm => lt_irrefl _ (hmin _ hm)
    rw [Finset.card_insert_of_notMem hn,Nat.add_comm]
    exact (left.join hxy hs).join right hs


assert_kernel_only angular_global
end TetraStereo.Engine.RingSaddle.Profile.Block
