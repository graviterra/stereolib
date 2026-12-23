import TetraStereo.Engine.RingRotorSplitHarvestReach

/-! # Divergent available width on the interiors of the reported cells -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
open GaussianBound
open Split.Storage (unpack refresh refresh_meas nearest nearest_meas white_row)
open Split.Storage.Device (resample putRow put_meas earned waiting wait_eq waiting_meas spending
  close_grid mass cube cube_spending)

variable {μ : Measure (Bath (Fin 2))} [IsProbabilityMeasure μ]

variable (D : Panel) {S : Model (Fin 2)} {ρ α σ h W p : ℝ} {axis : ℕ → Plane}

open Classical

theorem earned_diverges {X : Type*} {E : ℕ → Set X} {s f : ℕ → ℝ} {x : X}
    (hp : ∀ n, 0 ≤ f n)
    (hb : ∀ n, x ∈ E n → s n ≤ f n)
    (he : ∀ k : ℕ, ∃ n, (k:ℝ) < earned E s n x) : ¬ Summable f := by
  intro h
  obtain ⟨k,hk⟩ := exists_nat_gt (∑' n, f n)
  obtain ⟨n,hn⟩ := he k
  refine (not_le.mpr (hk.trans hn)) ?_
  refine le_trans (Finset.sum_le_sum ?_) (h.sum_le_tsum (Finset.range n) (fun j _ => hp j))
  intro j _
  by_cases he' : x ∈ E j
  · rw [indicator_of_mem he']
    exact hb j he'
  rw [indicator_of_notMem he']
  exact hp j

theorem width_nonneg (p : ℝ) (n : ℕ) : 0 ≤ D.width p n :=
  mul_nonneg (D.nonneg _) (Real.rpow_nonneg (by positivity) _)

variable (H : S.Planar ρ α σ axis) (hh : 0 < h)
  (hB : ∀ n v, (S.B (n+1)).symm v = h⁻¹ • (v + S.R (n+1) v))
  (hW : ∀ n, D.radius n ≤ W)
include H hh hB hW

theorem refill_safe (hR : Refill μ) (hd : ¬ Summable (D.width p)) (x : Phase (Fin 2)) :
    ∀ᵐ w ∂bath μ, ¬ Summable (fun n =>
      if D.safe (fun j => (S.positions x w.1 j).ofLp) w.2 n then D.width p n else 0) := by
  let u := fun n => if D.grid n = true ∧ 0 < n then D.width p n else 0
  let v := fun n => if D.grid n = true then 0 else D.width p n
  have hu (n) : 0 ≤ u n := ite_nonneg (D.width_nonneg _ _) le_rfl
  have hv (n) : 0 ≤ v n := ite_nonneg le_rfl (D.width_nonneg _ _)
  unfold bath
  by_cases hsum : Summable u
  · have hv' : ¬ Summable v := by
      intro he
      apply hd
      rw [← summable_nat_add_iff 1]
      refine ((summable_nat_add_iff 1).mpr (hsum.add he)).congr fun n => ?_
      cases hg : D.grid (n+1) <;> simp [u,v,hg]
    have hs := ae_all_iff.mpr fun k : ℕ => cube_spending (ι := Fin 2) hv
      (Nat.cast_nonneg (α := ℝ) k) hv'
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs] with w hw
    refine earned_diverges (fun n => ite_nonneg (D.width_nonneg _ _) le_rfl) ?_ hw
    intro n hn
    cases hg : D.grid n
    · simp [v,hg,Split.Storage.Device.safe,hn]
    simp only [v,hg,if_true]
    exact ite_nonneg (D.width_nonneg _ _) le_rfl
  have ht (n) (hn : 0 < u n) : 0 < n ∧ 0 < D.radius n := by
    unfold u at hn
    split at hn
    next h =>
      exact ⟨h.2,(D.nonneg n).lt_of_ne (fun he => by simp [width,← he] at hn)⟩
    exact (lt_irrefl _ hn).elim
  have hs := ae_all_iff.mpr fun k : ℕ =>
    D.middle_spending H hh hB hW hR x hu hsum ht (Nat.cast_nonneg (α := ℝ) k)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with w hw
  refine earned_diverges (fun n => ite_nonneg (D.width_nonneg _ _) le_rfl) ?_ hw
  intro n hn
  unfold u
  split
  next h =>
    rw [if_pos]
    simp only [Split.Storage.Device.safe,h.1,if_true]
    exact hn
  exact ite_nonneg (D.width_nonneg _ _) le_rfl

assert_kernel_only refill_safe
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
