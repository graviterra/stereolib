import TetraStereo.Gaussian.HatArithmeticDominant
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Graviterra — the exact transcendence degree of a separated presentation

Every coded monomial has sublinear exponent, so its power of two will be
a unit in the arithmetic center. Conversely, the common-denominator
presentation gives a continuum upper bound even on the entire field.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Coding

open Filter Function Cardinal Graviterra.Dyadic
open scoped Topology Cardinal

lemma score_control (p : Word) (n : ℕ) :
    level n * score p n ≤ n * p.sum (fun _ k => k) := by
  simp only [score,Finsupp.sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (controlled s n)

theorem negligible (p : Word) :
    Tendsto (fun n => (score p n : ℝ)/n) atTop (𝓝 0) := by
  let c := p.sum (fun _ k => k)
  have ht : Tendsto (fun n => (c:ℝ)/level n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp diverges)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop 0,diverges.eventually (eventually_gt_atTop 0)]
    with n hn hl
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hl),mul_comm,mul_comm (c:ℝ)]
  exact_mod_cast score_control p n

variable {K : Type} [Field K] {u : Ultrafilter ℕ} {N : ℕ → ℕ} (P : Precision K u N)

include P in
theorem field_bound : #K ≤ 𝔠 := by
  let f (v : (ℕ → ℤ) × (ℕ → ℤ)) := P.ρ v.1 / P.ρ v.2
  have hs : Surjective f := by
    intro x
    obtain ⟨j,a,_,hs,ha,_⟩ := P.common x 0
    exact ⟨(a,den j),(div_eq_iff hs).mpr (ha.symm.trans (mul_comm _ _))⟩
  apply (mk_le_of_surjective hs).trans_eq
  simp only [mk_prod,mk_arrow,mk_nat,mk_int,lift_id,aleph0_power_aleph0,continuum_mul_self]

variable [Algebra Field2 K]

include P in
theorem degree (h : AlgebraicIndependent Field2 (family P)) :
    Algebra.trdeg Field2 K = 𝔠 := by
  apply le_antisymm
  · rw [Algebra.trdeg]
    exact ciSup_le' fun i => (mk_set_le i.1).trans (field_bound P)
  have he : #Stream = 𝔠 := by
    rw [show Stream = (ℕ → Bool) from rfl,mk_arrow,mk_nat,mk_bool,lift_id,lift_id,two_power_aleph0]
  exact he.symm.trans_le h.cardinalMk_le_trdeg

#print axioms negligible
#print axioms field_bound
#print axioms degree

end Graviterra.Hat.Arithmetic.Coding
