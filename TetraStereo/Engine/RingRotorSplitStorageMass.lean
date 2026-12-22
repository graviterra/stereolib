import TetraStereo.Engine.RingRotorSplitStorageGrid

/-! # Lower probability of grid interiors on every surviving prefix -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {ι : Type*} [Fintype ι] {S : Schedule ι} (D : Device ι)
open Finset

lemma bump_bound (H : CompactSteps S) {W : ℝ} (hW : ∀ n, D.radius n ≤ W)
    (n : ℕ) (b : ι → Bool) (I : Finset (ι × ℕ)) :
    ∑ t ∈ I, D.bump S n b t ^ 2 ≤ Fintype.card ι * (W/(H.lo*H.lo))^2 := by
  classical
  let J := I.filter (fun t => t.2 = n)
  have he : ∑ t ∈ J, D.bump S n b t ^ 2 = ∑ t ∈ I, D.bump S n b t ^ 2 := by
    refine sum_subset (filter_subset _ _) fun t ht h => ?_
    have hh : t.2 ≠ n := fun e => h (mem_filter.mpr ⟨ht,e⟩)
    simp [bump,hh]
  rw [← he]
  have hc : J.card ≤ Fintype.card ι := by
    rw [← card_univ]
    apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    intro t ht t' ht' h
    exact Prod.ext h ((mem_filter.mp ht).2.trans (mem_filter.mp ht').2.symm)
  have hp := H.hlo
  have hx := D.nonneg n
  have hn := hx.trans (hW n)
  calc
    _ ≤ ∑ _t ∈ J, (W/(H.lo*H.lo))^2 := by
      apply sum_le_sum
      intro t _
      have hu := H.second n
      have hv := H.hlo.trans_le (H.σ t.1 n).1
      unfold bump
      split
      · exact pow_le_pow_left₀ (by positivity) (div_le_div₀ hn (hW n)
          (by positivity) (mul_le_mul (H.b n).1 (H.σ _ n).1 hp.le hu.le)) 2
      · norm_num
        positivity
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _)

theorem mass {J : Type*} [Fintype J] [Nonempty J] {Ω : Type*}
    {B p : ℝ} (hp : 0 < p) (A E : Set (Ω → ℝ)) (h : p ≤ (white Ω).real A)
    (hm : MeasurableSet E) (u : J → Ω → ℝ)
    (hu : ∀ j I, ∑ t ∈ I, u j t ^ 2 ≤ B)
    (he : ∀ x ∈ A, ∃ j, u j + x ∈ E) :
    (p / (Fintype.card J : ℝ))^2 / Real.exp B ≤ (white Ω).real E := by
  let f := fun j => (fun x => u j + x) ⁻¹' E
  have hs : A ⊆ ⋃ j, f j := fun x hx => mem_iUnion.mpr (he x hx)
  have hh := h.trans ((measureReal_mono hs).trans (measureReal_iUnion_fintype_le f))
  have hc : 0 < (Fintype.card J : ℝ) := by positivity
  have hl : ∑ _j : J, p / (Fintype.card J : ℝ) ≤ ∑ j, (white Ω).real (f j) := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hc.ne']
    exact hh
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty hl
  have hb := stream_bound (u j) 0 (B := B) (by simpa using hu j) E hm
  have hz : shifted (0 : Ω → ℝ) = white Ω := by simp [shifted, Measure.map_id']
  rw [hz,shifted,map_measureReal_apply (by fun_prop) hm] at hb
  rw [div_le_iff₀ (Real.exp_pos B),mul_comm]
  exact (pow_le_pow_left₀ (by positivity) hj 2).trans hb

assert_kernel_only bump_bound
assert_kernel_only mass
end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
