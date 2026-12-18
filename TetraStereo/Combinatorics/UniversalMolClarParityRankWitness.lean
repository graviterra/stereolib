import TetraStereo.Combinatorics.UniversalMolClarParityRawGauge
import TetraStereo.Combinatorics.UniversalMolClarParityOrthant

/-! # A nontrivial analytic witness for an open orthant of maximal rank -/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter Comparison
open scoped Classical Topology ComplexConjugate ContDiff
noncomputable section
variable {D Ω : Type*} [Fintype D] {r : D}

def RankPoint (F : Space (Axes r) → Space (Axes r)) (y : Space (Axes r)) :=
  0 < y (root r) ∧ (∀ i, y i ≠ 0) ∧
    ∀ z, dimOut (fderiv ℝ F z) ≤ dimOut (fderiv ℝ F y)

theorem rank_witness {F : Space (Axes r) → Space (Axes r)} (c : ContDiff ℝ ω F) :
    ∃ g : (D → ℂ) → ℝ, ContDiff ℝ ω g ∧ (∃ a, g a ≠ 0) ∧
      ∀ a, g a ≠ 0 → RankPoint F (rawGauge r a) := by
  obtain ⟨f,h,w,t⟩ := maximal_function c
  let g (a : D → ℂ) := f (rawGauge r a) * ∏ i, rawGauge r a i
  have smooth : ContDiff ℝ ω g := by
    have cg := rawGauge_analytic r
    unfold g
    fun_prop
  refine ⟨g,smooth,?_,?_⟩
  · obtain ⟨y,p,n⟩ := positive_witness h w
    obtain ⟨a,k⟩ := hit_rawGauge (p (root r))
    refine ⟨a,?_⟩
    unfold g
    rw [k]
    exact mul_ne_zero n (prod_ne_zero_iff.mpr (fun i _ => (p i).ne'))
  intro a n
  obtain ⟨b,e⟩ := mul_ne_zero_iff.mp n
  have u (i) : rawGauge r a i ≠ 0 := (prod_ne_zero_iff.mp e) _ (mem_univ i)
  have k : 0 ≤ rawGauge r a (root r) := by
    rw [root_rawGauge];exact Complex.normSq_nonneg _
  exact ⟨lt_of_le_of_ne k (u _).symm,u,t _ b⟩

theorem square_analytic {q : Readout D} {W : Ω → Readout D} (e : Ω ↪ Drop (root r))
    (a : ContDiff ℝ ω q.read) (b : ∀ i, ContDiff ℝ ω (W i).read) :
    ContDiff ℝ ω (square (pad q W e)) := by
  refine contDiff_pi.mpr fun j => ?_
  have c : ContDiff ℝ ω (pad q W e j).read := by
    unfold pad
    split
    · exact a
    split
    · exact b _
    exact contDiff_const
  exact c.comp (emit r).toContinuousLinearMap.contDiff

assert_kernel_only rank_witness
end
end TetraStereo.Clar.Parity
