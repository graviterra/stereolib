import TetraStereo.Combinatorics.FourLawWPenalty

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n p : ℕ} [NeZero n] {x b : Word n} {f g : Scalar n} {t : ℝ}

def nulls (x b : Word n) : Submodule ℝ (EuclideanSpace ℝ (blocks x)) where
  carrier := {v | ∃ f : Scalar n, Order raw 2 f ∧ f b = 0 ∧
    ∀ z : blocks x, Real.sqrt (charge b z.val) * f z.val = v z}
  zero_mem' := ⟨fun _ => 0, (Order.const 0).raise (by decide),rfl,fun _ => mul_zero _⟩
  add_mem' := by
    rintro v w ⟨f,hf,zf,ef⟩ ⟨g,hg,zg,eg⟩
    exact ⟨_,hf.add hg,by simp [zf,zg],fun z => by rw [mul_add,ef,eg];rfl⟩
  smul_mem' := by
    rintro r v ⟨f,hf,zf,ef⟩
    exact ⟨_,(Order.const r).mul hf,by simp [zf],fun z => by rw [mul_left_comm,ef];rfl⟩

/-- The normalized best fit exists even when the penalty matrix is
singular. Project away all quadratics vanishing at the target. -/
theorem optimizer (hb : b ∈ blocks x) : ∃ h, Optimal x b h := by
  let L := nulls x b
  let v : EuclideanSpace ℝ (blocks x) := WithLp.toLp 2 fun z => Real.sqrt (charge b z.val)
  let u := L.orthogonalProjectionFn v
  obtain ⟨g,og,zg,eg⟩ : ∃ g : Scalar n, Order raw 2 g ∧ g b = 0 ∧
      ∀ z : blocks x, Real.sqrt (charge b z.val) * g z.val = u z :=
    L.orthogonalProjectionFn_mem v
  let h := fun z => 1 - g z
  have oh : Order raw 2 h := ((Order.const _).raise (by decide : 0 ≤ 2)).sub og
  have zh : h b = 1 := by simp [h,zg]
  have vanish (f : Scalar n) (of' : Order raw 2 f) (zf : f b = 0) :
      pairCost x b h f = 0 := by
    let w : EuclideanSpace ℝ (blocks x) := WithLp.toLp 2 fun z =>
      Real.sqrt (charge b z.val) * f z.val
    have hw : w ∈ L := ⟨f,of',zf,fun _ => rfl⟩
    have eq : inner ℝ (v-u) w = 0 := L.orthogonalProjectionFn_inner_eq_zero v w hw
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct] at eq
    rw [pairCost,← sum_coe_sort (blocks x),← eq]
    refine sum_congr rfl fun z _ => ?_
    simp only [Pi.star_apply,star_trivial]
    change charge b z.val * (1 - g z.val) * f z.val =
      Real.sqrt (charge b z.val) * f z.val * (Real.sqrt (charge b z.val) - u z)
    rw [← eg z]
    linear_combination (-(1 - g z.val)* f z.val) *
      (Real.sq_sqrt (charge_nonneg hb z.property))
  refine ⟨h,oh,zh,?_⟩
  intro f of'
  have a := vanish (fun z => f z - f b * h z)
    (of'.sub ((Order.const _).mul oh)) (by simp [zh])
  rw [← sub_eq_zero,← a]
  unfold pairCost
  rw [sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem dual_iff (hb : b ∈ blocks x) : ¬ Forced x b ↔ ∃ h, Dual x b h := by
  constructor
  · intro fail
    obtain ⟨h,oh⟩ := optimizer hb
    exact ⟨_,obstruction oh (not_lt.mp (fail ∘ (cutoff_optimal hb oh).mpr))⟩
  rintro ⟨h,cert⟩
  exact forbid hb cert

theorem no_fit_iff (x : Word n) : ¬ Wins x ↔ ∀ b ∈ blocks x, ∃ h, Dual x b h := by
  constructor
  · intro fail b hb
    apply (dual_iff hb).mp
    rintro ⟨f,o,pos⟩
    exact fail ⟨b,hb,f,o,pos⟩
  rintro all0 ⟨b,hb,f,o,pos⟩
  exact (dual_iff hb).mpr (all0 b hb) ⟨f,o,pos⟩

assert_kernel_only optimizer
assert_kernel_only dual_iff
assert_kernel_only no_fit_iff
#print axioms dual_iff

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
