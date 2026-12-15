import TetraStereo.Combinatorics.UniversalCellAlgebraicPoly
import Mathlib.Topology.Order.Monotone

/-!
# Algebraicity of exact real thresholds

Every boundary point of a one-variable rational formula is a root of
its computed cut polynomial. This includes unattained finite infima and
suprema. The proof does not require the accepted set to be a ray.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Polynomial Energy Set Filter Topology

variable (f : Formula Unit)

theorem cut_at_frontier (a : ℝ)
    (ha : a ∈ frontier {t : ℝ | f.Holds (fun _ => t)}) :
    aeval a (cutPolynomial f) = 0 := by
  rw [cutPolynomial_aeval]
  by_contra hn
  let S := {t : ℝ | f.Holds (fun _ => t)}
  have eq (t : ℝ) : Function.update (fun _ : Unit => (0:ℝ)) () t = fun _ => t := by
    funext u
    cases u
    simp
  have h : ∀ᶠ t in 𝓝 a, t ∈ S ↔ a ∈ S := by
    simpa only [S,mem_setOf_eq,eq] using stable_off_cuts () (fun _ => 0) f a hn
  by_cases hx : a ∈ S
  · exact ha.2 (mem_interior_iff_mem_nhds.mpr (h.mono fun _ e => e.mpr hx))
  have hc : a ∈ frontier Sᶜ := by rw [frontier_compl]; exact ha
  exact hc.2 (mem_interior_iff_mem_nhds.mpr (h.mono fun _ e => mt e.mp hx))

theorem cut_at_infimum (hne : {t : ℝ | f.Holds (fun _ => t)}.Nonempty)
    (hb : BddBelow {t : ℝ | f.Holds (fun _ => t)}) :
    aeval (sInf {t : ℝ | f.Holds (fun _ => t)}) (cutPolynomial f) = 0 := by
  refine cut_at_frontier f _ ⟨csInf_mem_closure hne hb,fun hi => ?_⟩
  obtain ⟨l,u,⟨hl,hu⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨t,lt,ht⟩ := exists_between hl
  exact ht.not_ge (csInf_le hb (sub ⟨lt,ht.trans hu⟩))

theorem cut_at_supremum (hne : {t : ℝ | f.Holds (fun _ => t)}.Nonempty)
    (hb : BddAbove {t : ℝ | f.Holds (fun _ => t)}) :
    aeval (sSup {t : ℝ | f.Holds (fun _ => t)}) (cutPolynomial f) = 0 := by
  refine cut_at_frontier f _ ⟨csSup_mem_closure hne hb,fun hi => ?_⟩
  obtain ⟨l,u,⟨hl,hu⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨t,ht,lt⟩ := exists_between hu
  exact ht.not_ge (le_csSup hb (sub ⟨hl.trans ht,lt⟩))

theorem cut_at_singleton (a : ℝ) (h : ∀ t : ℝ, f.Holds (fun _ => t) ↔ t = a) :
    aeval a (cutPolynomial f) = 0 := by
  apply cut_at_frontier
  have e : {t : ℝ | f.Holds (fun _ => t)} = {a} := Set.ext h
  rw [e,frontier,interior_singleton,diff_empty]
  exact subset_closure (mem_singleton _)

theorem algebraic_of_frontier (a : ℝ)
    (ha : a ∈ frontier {t : ℝ | f.Holds (fun _ => t)}) : IsAlgebraic ℚ a :=
  ⟨_,(cutPolynomial_spec f).1,cut_at_frontier f a ha⟩

theorem algebraic_of_infimum (hne : {t : ℝ | f.Holds (fun _ => t)}.Nonempty)
    (hb : BddBelow {t : ℝ | f.Holds (fun _ => t)}) :
    IsAlgebraic ℚ (sInf {t : ℝ | f.Holds (fun _ => t)}) :=
  ⟨_,(cutPolynomial_spec f).1,cut_at_infimum f hne hb⟩

theorem algebraic_of_supremum (hne : {t : ℝ | f.Holds (fun _ => t)}.Nonempty)
    (hb : BddAbove {t : ℝ | f.Holds (fun _ => t)}) :
    IsAlgebraic ℚ (sSup {t : ℝ | f.Holds (fun _ => t)}) :=
  ⟨_,(cutPolynomial_spec f).1,cut_at_supremum f hne hb⟩

theorem algebraic_of_singleton (a : ℝ) (h : ∀ t : ℝ, f.Holds (fun _ => t) ↔ t = a) :
    IsAlgebraic ℚ a :=
  ⟨_,(cutPolynomial_spec f).1,cut_at_singleton f a h⟩

theorem bounded_singleton_witness (a : ℝ) (h : ∀ t : ℝ, f.Holds (fun _ => t) ↔ t = a) :
    ∃ p : ℚ[X], p ≠ 0 ∧ p.natDegree ≤ cutBound () f ∧ aeval a p = 0 :=
  ⟨_,(cutPolynomial_spec f).1,(cutPolynomial_spec f).2.1,cut_at_singleton f a h⟩

/- A strict irrational threshold, with a redundant equality whose
difference is the zero polynomial. -/
#guard cutCoeffs (Formula.and
  (.eq (.var ()) (.var ())) (.lt 2 (.mul (.var ()) (.var ())))) = [2,0,-1]

assert_kernel_only cut_at_frontier
assert_kernel_only algebraic_of_singleton
assert_kernel_only algebraic_of_infimum
assert_kernel_only algebraic_of_supremum
assert_kernel_only bounded_singleton_witness

end TetraStereo.Combinatorics.Universal.Cell
