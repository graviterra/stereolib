import TetraStereo.Replication.FiberDual

/-!
# From a margin bound to a single mixture

A universal bound against probability distributions on probes gives
a common mixture on the rivals, with the same bound on every probe.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset Fiber

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]

theorem mixture (g : I → J → ℝ) (b : ℝ)
    (upper : ∀ p ∈ stdSimplex ℝ J, ∀ δ : ℝ, (∀ i, δ ≤ ∑ j, g i j * p j) → δ ≤ b) :
    ∃ w ∈ stdSimplex ℝ I, ∀ j, (∑ i, w i * g i j) ≤ b := by
  classical
  let f := fun i j => -g i j
  let y : J → ℝ := fun _ => -b
  suffices hs : ∀ c : J → ℝ, 0 ≤ c → value c y ≤ height f c by
    obtain ⟨w,hw,le⟩ := (support_iff f y).mpr hs
    refine ⟨w,hw,fun j => ?_⟩
    simpa [mean,f,y,sum_neg_distrib] using le j
  intro c hc
  let s := ∑ j, c j
  obtain ⟨i,_,mi⟩ := exists_min_image univ (fun i => ∑ j, g i j * c j) univ_nonempty
  apply le_trans _ (value_le f c i)
  rcases (show 0 ≤ s from sum_nonneg fun j _ => hc j).eq_or_lt with hz|hz
  · have all := (sum_eq_zero_iff_of_nonneg (s := univ) (f := c) (fun j _ => hc j)).mp hz.symm
    simp [value, show ∀ j, c j = 0 from fun j => all j (mem_univ _)]
  let p := fun j => c j * s⁻¹
  have hp : p ∈ stdSimplex ℝ J := by
    refine ⟨fun j => mul_nonneg (hc j) (inv_nonneg.mpr hz.le), ?_⟩
    simp only [p, ← sum_mul]
    exact mul_inv_cancel₀ hz.ne'
  have ub := upper p hp ((∑ j, g i j * c j) / s) (by
    intro k
    simp only [p, ← mul_assoc, ← sum_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mi k (mem_univ _)) (inv_nonneg.mpr hz.le))
  have a := (div_le_iff₀ hz).mp ub
  simp only [value, y, f, mul_neg, sum_neg_distrib, neg_le_neg_iff, ← sum_mul]
  simpa only [s, mul_comm] using a

#print axioms mixture
end Replication.GraphMargin
