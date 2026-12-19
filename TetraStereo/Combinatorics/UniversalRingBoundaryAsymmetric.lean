import TetraStereo.Combinatorics.UniversalRingBoundaryDegree
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Constructions.SumProd

/-!
# A fold and an unchanged sheet

A finite continuous open closed measurement can have degree two at a
boundary value and degree three at every other value. Only one of the two
inputs at the boundary branches. A uniform multiplicity law therefore
needs more than these topological hypotheses.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Measurement.Asymmetric
open Set Filter Topology Sum
noncomputable section

abbrev Y := Set.Ici (0 : ℝ)
abbrev X := ℝ ⊕ Y

def origin : Y := ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩
def f : X → Y := Sum.elim (fun t => ⟨|t|, abs_nonneg t⟩) id

theorem continuous_f : Continuous f :=
  continuous_sumElim.mpr ⟨continuous_abs.subtype_mk _, continuous_id⟩

theorem fiber_f (y : Y) :
    fiber f y = {inl y.val, inl (-y.val), inr y} := by
  ext x
  cases x with
  | inl a =>
    simp only [fiber, mem_setOf_eq, mem_insert_iff, mem_singleton_iff, inl.injEq,
      reduceCtorEq, or_false]
    change (⟨|a|, abs_nonneg a⟩ : Y) = y ↔ _
    rw [Subtype.ext_iff]
    exact abs_eq y.property
  | inr b => simp [fiber, f]

theorem image_f (U : Set X) :
    f '' U = (fun y : Y => inl y.val) ⁻¹' U ∪
      (fun y : Y => inl (-y.val)) ⁻¹' U ∪ inr ⁻¹' U := by
  ext y
  change (∃ x ∈ U, x ∈ fiber f y) ↔ _
  rw [fiber_f]
  simp [and_or_left, exists_or, or_assoc]

theorem open_f : IsOpenMap f := by
  intro U h
  rw [image_f]
  exact ((h.preimage (continuous_inl.comp continuous_subtype_val)).union
    (h.preimage (continuous_inl.comp continuous_subtype_val.neg))).union (h.preimage continuous_inr)

theorem closed_f : IsClosedMap f := by
  intro U h
  rw [image_f]
  exact ((h.preimage (continuous_inl.comp continuous_subtype_val)).union
    (h.preimage (continuous_inl.comp continuous_subtype_val.neg))).union (h.preimage continuous_inr)

theorem finite_f (y : Y) : (fiber f y).Finite := by
  rw [fiber_f]
  exact ((Set.finite_singleton _).insert _).insert _

theorem degree_origin : degree f origin = 2 := by
  rw [degree, fiber_f]
  simp only [origin, neg_zero, insert_idem]
  rw [Set.ncard_pair (by simp)]

theorem degree_other (y : Y) (hy : y ≠ origin) : degree f y = 3 := by
  have p : 0 < y.val := lt_of_le_of_ne y.property (fun e => hy (Subtype.ext e.symm))
  have ne := ne_of_gt (lt_trans (neg_neg_of_pos p) p)
  rw [degree, fiber_f, Set.ncard_insert_of_notMem (by simp; exact ne), Set.ncard_pair (by simp)]

theorem bound_f : ∃ n, ∀ y, degree f y ≤ n := by
  refine ⟨3, fun y => ?_⟩
  by_cases h : y = origin
  · rw [h, degree_origin]
    decide
  exact (degree_other y h).le

theorem branch_left : Branch f (inl 0) := by
  intro U u inj
  have a : ∀ᶠ x : ℝ in 𝓝 0, (inl x : X) ∈ U := continuous_inl.continuousAt u
  have b : ∀ᶠ x : ℝ in 𝓝 0, (inl (-x) : X) ∈ U :=
    (continuous_neg.continuousAt (x := (0 : ℝ))).eventually (by simpa using a)
  obtain ⟨x, ⟨hx, hn⟩, p⟩ := (((a.and b).filter_mono (nhdsWithin_le_nhds
    (s := Ioi 0))).and (eventually_mem_nhdsWithin)).exists
  have e : (inl x : X) = inl (-x) := inj hx hn (by simp [f])
  exact (ne_of_gt (lt_trans (neg_neg_of_pos p) p)) (Sum.inl.inj e)

theorem regular_right (y : Y) : ¬ Branch f (inr y) := by
  intro h
  apply h _ (isOpen_range_inr.mem_nhds (Set.mem_range_self y))
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
  exact congrArg inr (show a = b from e)

theorem frontier_origin : origin ∈ frontier (constantPart f) :=
  (frontier_iff open_f closed_f finite_f continuous_f bound_f origin).mpr
    ⟨inl 0, by simp [f, origin], branch_left⟩

theorem nondivisible (y : Y) (hy : y ≠ origin) : ¬ degree f origin ∣ degree f y := by
  rw [degree_origin, degree_other y hy]
  decide

/-- Divisibility fails in every neighborhood of the frontier value. -/
theorem not_eventually_divides :
    ¬ ∀ᶠ y in 𝓝 origin, degree f origin ∣ degree f y := by
  intro h
  apply frontier_origin.2
  rw [(constant_open f).interior_eq]
  change ∀ᶠ y in 𝓝 origin, degree f y = degree f origin
  exact h.mono fun y hy =>
    congrArg (degree f) (by_contra fun ne => nondivisible y ne hy)

assert_kernel_only continuous_f
assert_kernel_only fiber_f
assert_kernel_only image_f
assert_kernel_only open_f
assert_kernel_only closed_f
assert_kernel_only finite_f
assert_kernel_only degree_origin
assert_kernel_only degree_other
assert_kernel_only bound_f
assert_kernel_only branch_left
assert_kernel_only regular_right
assert_kernel_only frontier_origin
assert_kernel_only nondivisible
assert_kernel_only not_eventually_divides

end
end TetraStereo.Combinatorics.RingBoundary.Measurement.Asymmetric
