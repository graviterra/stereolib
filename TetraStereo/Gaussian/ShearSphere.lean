import TetraStereo.Gaussian.ShearRational
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Graviterra — compactifying depth-dependent score tests

Positive rescaling leaves the accepted words unchanged. Replace the zero test by
a strictly negative threshold before taking unit representatives. Their limit
along any ultrafilter is still a nonzero test. The word count estimates then
control the cost of passing to this fixed limiting test.
-/

noncomputable section
namespace Graviterra.Shear.Test
open Filter Topology

lemma signed_smul (r a : ℝ) (x : Bool) :
    signed (r*a) x = r * signed a x := by
  cases x <;> simp [signed]

lemma margin_smul (p : Test) (r : ℝ) (N : ℕ) {m : ℕ} (w : Word m) :
    (r • p).margin N w = r * p.margin N w := by
  simp only [margin, score, weighted_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    triple, signed_smul, threshold, mul_sub, Finset.mul_sum, mul_add]
  ring

def unitTest (p : Test) : Test :=
  if p = 0 then (0,0,0,-1) else ‖p‖⁻¹ • p

lemma unitTest_norm (p : Test) : ‖p.unitTest‖ = 1 := by
  unfold unitTest
  split
  · simp [Prod.norm_def]
  rename_i h
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma unitTest_iff (p : Test) (N : ℕ) {m : ℕ} (w : Word m) :
    0 ≤ p.unitTest.margin N w ↔ 0 ≤ p.margin N w := by
  unfold unitTest
  split
  · rename_i h
    subst p
    simp [margin, score, weighted_sum, threshold, triple, signed]
  rename_i h
  rw [margin_smul, mul_nonneg_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr h))]

theorem unit_limit (u : Ultrafilter ℕ) (p : ℕ → Test) :
    ∃ a : Test, a ≠ 0 ∧ Tendsto (fun n => (p n).unitTest) u (𝓝 a) := by
  obtain ⟨a,ha,ht⟩ := (isCompact_sphere (0 : Test) 1).ultrafilter_le_nhds'
    (u.map (fun n => (p n).unitTest))
    (show ∀ᶠ n in (u : Filter ℕ), (p n).unitTest ∈ Metric.sphere (0 : Test) 1 from
      Eventually.of_forall (fun n => mem_sphere_zero_iff_norm.mpr (unitTest_norm _)))
  refine ⟨a,?_,ht⟩
  exact norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp ha).trans_ne one_ne_zero)

theorem tendsto_error {l : Filter ℕ} {p : ℕ → Test} {a : Test}
    (h : Tendsto p l (𝓝 a)) :
    Tendsto (fun n => (a - p n).error) l (𝓝 0) := by
  have ht : Tendsto (fun n => a - p n) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a)).sub h
  have hh := (((ht.fst_nhds.pow 2).add (ht.snd_nhds.fst_nhds.pow 2)).add
    (ht.snd_nhds.snd_nhds.fst_nhds.pow 2)).const_mul 2
  simpa [error, variance] using hh.add (ht.snd_nhds.snd_nhds.snd_nhds.pow 2)

#print axioms unit_limit
#print axioms tendsto_error

end Graviterra.Shear.Test
end
