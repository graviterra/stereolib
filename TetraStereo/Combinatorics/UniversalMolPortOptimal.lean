import TetraStereo.Combinatorics.UniversalMolPortFive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharpness of the degree-five reciprocal-index certificate

Evaluation at one is a signed linear combination of just six samples.
The positive weights sum to 709309/165. At this endpoint every sample
must saturate its own bound, which determines the entire polynomial.
Zero is an accumulation point, so no additional bound is required there
for a separator valid at every proper integer index.

This optimizes a particular certificate. It places no lower bound on
the number of tests needed to distinguish arbitrary systems.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

def DegreeFive (P : ℚ → ℚ) : Prop :=
  ∃ a b c d e f : ℚ, ∀ x, P x = a + b*x + c*x^2 + d*x^3 + e*x^4 + f*x^5

def FiveNodes (P : ℚ → ℚ) : Prop :=
  (0 ≤ P (1/2) ∧ P (1/2) ≤ 1) ∧ (0 ≤ P (1/3) ∧ P (1/3) ≤ 1) ∧
  (0 ≤ P (1/4) ∧ P (1/4) ≤ 1) ∧ (0 ≤ P (1/7) ∧ P (1/7) ≤ 1) ∧
  (0 ≤ P (1/25) ∧ P (1/25) ≤ 1) ∧ (0 ≤ P 0 ∧ P 0 ≤ 1)

theorem five_interpolation (P : ℚ → ℚ) (h : DegreeFive P) :
    P 1 = 13824/115 * P (1/2) - 13122/11 * P (1/3) +
      16384/7 * P (1/4) - 33614/15 * P (1/7) +
      9765625/5313 * P (1/25) - 864 * P 0 := by
  obtain ⟨a,b,c,d,e,f,H⟩ := h
  simp only [H]
  ring

theorem five_interval (P : ℚ → ℚ) (h : DegreeFive P) (hs : FiveNodes P) :
    -(709144/165) ≤ P 1 ∧ P 1 ≤ 709309/165 := by
  obtain ⟨⟨a,A⟩,⟨b,B⟩,⟨c,C⟩,⟨d,D⟩,⟨e,E⟩,⟨f,F⟩⟩ := hs
  constructor
  · linarith only [five_interpolation P h,a,B,c,D,e,F]
  · linarith only [five_interpolation P h,A,b,C,d,E,f]

theorem optimal_five (P : ℚ → ℚ) (h : DegreeFive P) (hs : FiveNodes P) :
    |P 1| ≤ 709309/165 := by
  obtain ⟨lo,hi⟩ := five_interval P h hs
  exact abs_le.mpr ⟨by linarith only [lo],hi⟩

open Filter Topology in
theorem five_nodes (P : ℚ → ℚ) (h : DegreeFive P)
    (good : ∀ d : ℕ, 1 < d → 0 ≤ P (d : ℚ)⁻¹ ∧ P (d : ℚ)⁻¹ ≤ 1) : FiveNodes P := by
  obtain ⟨a,b,c,d,e,f,H⟩ := h
  have hc : Continuous P := by
    rw [show P = fun x => a + b*x + c*x^2 + d*x^3 + e*x^4 + f*x^5 from funext H]
    fun_prop
  have hz : P 0 ∈ Set.Icc (0 : ℚ) 1 := by
    apply isClosed_Icc.mem_of_tendsto ((hc.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat)
    exact (eventually_gt_atTop (1 : ℕ)).mono good
  refine ⟨?_,?_,?_,?_,?_,hz⟩
  · simpa [one_div] using good 2 (by decide)
  · simpa [one_div] using good 3 (by decide)
  · simpa [one_div] using good 4 (by decide)
  · simpa [one_div] using good 7 (by decide)
  · simpa [one_div] using good 25 (by decide)

theorem optimal_five_all (P : ℚ → ℚ) (h : DegreeFive P)
    (good : ∀ d : ℕ, 1 < d → 0 ≤ P (d : ℚ)⁻¹ ∧ P (d : ℚ)⁻¹ ≤ 1) :
    |P 1| ≤ 709309/165 :=
  optimal_five P h (five_nodes P h good)

theorem optimal_five_sharp :
    DegreeFive five ∧ FiveNodes five ∧ |five 1| = 709309/165 := by
  have h : DegreeFive five := by
    refine ⟨0,352381/5940,-6670864/5940,43793141/5940,-115314134/5940,103374600/5940,?_⟩
    intro x
    unfold five
    ring
  exact ⟨h,five_nodes five h five_bounds,by rw [five_one]; norm_num⟩

private theorem saturated (P : ℚ → ℚ) (h : DegreeFive P) (hs : FiveNodes P)
    (he : |P 1| = 709309/165) :
    P (1/2) = 1 ∧ P (1/3) = 0 ∧ P (1/4) = 1 ∧
    P (1/7) = 0 ∧ P (1/25) = 1 ∧ P 0 = 0 := by
  have top : P 1 = 709309/165 := by
    rcases le_total 0 (P 1) with hpos|hneg
    · rwa [abs_of_nonneg hpos] at he
    · rw [abs_of_nonpos hneg] at he
      linarith only [he,(five_interval P h hs).1]
  obtain ⟨⟨_,A⟩,⟨b,_⟩,⟨_,C⟩,⟨d,_⟩,⟨_,E⟩,⟨f,_⟩⟩ := hs
  have z := five_interpolation P h
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [z,top,A,b,C,d,E,f]

set_option maxHeartbeats 1200000 in
/-- Equality forces every coefficient, including the constant term. -/
theorem optimal_five_unique (P : ℚ → ℚ) (h : DegreeFive P) (hs : FiveNodes P) :
    |P 1| = 709309/165 ↔ P = five := by
  constructor
  · intro he
    obtain ⟨n₂,n₃,n₄,n₇,n₂₅,n₀⟩ := saturated P h hs he
    obtain ⟨a,b,c,d,e,f,H⟩ := h
    simp only [H] at n₂ n₃ n₄ n₇ n₂₅ n₀
    have ha : a = 0 := by simpa using n₀
    have hb : b = 352381/5940 := by linarith only [n₂,n₃,n₄,n₇,n₂₅,ha]
    have hc : c = -6670864/5940 := by linarith only [n₂,n₃,n₄,n₇,n₂₅,ha]
    have hd : d = 43793141/5940 := by linarith only [n₂,n₃,n₄,n₇,n₂₅,ha]
    have he' : e = -115314134/5940 := by linarith only [n₂,n₃,n₄,n₇,n₂₅,ha]
    have hf : f = 103374600/5940 := by linarith only [n₂,n₃,n₄,n₇,n₂₅,ha]
    funext x
    rw [H,ha,hb,hc,hd,he',hf]
    unfold five
    ring
  · rintro rfl
    exact optimal_five_sharp.2.2

assert_kernel_only five_interpolation
assert_kernel_only five_interval
assert_kernel_only optimal_five
assert_kernel_only five_nodes
assert_kernel_only optimal_five_all
assert_kernel_only optimal_five_sharp
assert_kernel_only optimal_five_unique
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
