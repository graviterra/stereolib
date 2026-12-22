import TetraStereo.Gaussian.HatArithmeticInjective
import TetraStereo.Gaussian.HatArithmeticNormalized

/-!
# Graviterra — spherical completeness and self-injectivity of the center

A diagonal sequence of dyadic scalars can approximate any nested sequence
of balls, even when their rank radii stay strictly positive. Control the
denominator of the diagonal at the same time. This proves self-injectivity
of the actual arithmetic center, with no extra saturation hypothesis.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Sequences

open Filter Function Orders
open scoped Topology

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

theorem differences (a b : moderate S N) :
    Tendsto (normalized N (a-b).val) (along S)
      (𝓝 ((valuation d hn).v ((model d hn).action a - (model d hn).action b))) := by
  rw [← map_sub]
  exact exact_order d hn (a-b)

theorem sequential : (valuation d hn).Sequential := by
  intro x r h
  choose a ha using fun i => (model d hn).onto (x i)
  have good (j : ℕ) : ∀ᶠ n in along S,
      (needed ((a j).val n) : ℝ) / N n < tol j ∧
      ∀ i ∈ Finset.range (j+1), r i - tol j < normalized N (a j - a i).val n := by
    have hs := (moderate_order (a j).val).mp (a j).property
    unfold Slow at hs
    apply Eventually.and (hs.eventually (gt_mem_nhds (tol_pos j)))
    apply (eventually_all_finset _).mpr
    intro i hi
    have ht := differences d hn (a j) (a i)
    rw [ha,ha] at ht
    have h' := h i j (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    exact ht.eventually (lt_mem_nhds ((sub_lt_self _ (tol_pos j)).trans_le h'))
  obtain ⟨k,hk,hg⟩ := diagonal S good
  let z := fun n => (a (k n)).val n
  have hm : z ∈ moderate S N := by
    apply (moderate_order z).mpr
    unfold Slow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tol_zero.comp hk)
      (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (hg.mono fun _ h' => h'.1.le)
  let t : moderate S N := ⟨z,hm⟩
  refine ⟨(model d hn).action t,fun i => ?_⟩
  have ht := differences d hn t (a i)
  rw [ha] at ht
  have hl := (tendsto_const_nhds (x := r i)).sub (tol_zero.comp hk)
  rw [sub_zero] at hl
  apply le_of_tendsto_of_tendsto hl ht
  filter_upwards [hg,hk.eventually (eventually_ge_atTop i)] with n h' hn'
  exact (h'.2 i (Finset.mem_range.mpr (Nat.lt_succ_of_le hn'))).le

theorem balls : (valuation d hn).Spherical := (valuation d hn).spherical (sequential d hn)

include d hn in
theorem extend : Valued.SelfInjective (Center S) :=
  (valuation d hn).self_injective (detect d hn) (full_interval d hn) (balls d hn)

theorem gaussian_extension (I : Type) [Fintype I] [Nonempty I]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian I u hu
    letI := rational G (gaussianAlphabet I u hu).good
    let d := gaussian_dyadic I u hu
    let h := depth_diverges I u hu
    (valuation d h).Spherical ∧ Valued.SelfInjective (Center G) := by
  let G := Shear.gaussian I u hu
  letI := rational G (gaussianAlphabet I u hu).good
  have d := gaussian_dyadic I u hu
  have h := depth_diverges I u hu
  exact ⟨balls d h,extend d h⟩

#print axioms differences
#print axioms sequential
#print axioms balls
#print axioms extend
#print axioms gaussian_extension

end Graviterra.Hat.Arithmetic.Sequences
