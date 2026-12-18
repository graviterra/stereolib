import TetraStereo.Combinatorics.UniversalMolClarParityRankWitness

/-! # Recoverable vectors lie in a proper analytic zero set

For an undersized panel a point of maximal rank in an open
orthant cannot be determined. This gives a single nontrivial
analytic function vanishing on every successful raw vector.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter Comparison MeasureTheory
open scoped Classical Topology ComplexConjugate ContDiff
noncomputable section
variable {D Ω : Type*} [Fintype D] [Fintype Ω] {r : D}
  {q : Readout D} {W : Ω → Readout D}

theorem rank_not_determined (s : Drop r) (e : Ω ↪ Drop (root r))
    (live : ∀ a, a ≠ 0 → 0 < q.read a)
    (few : Fintype.card Ω < required (Fintype.card D)) {y : Space (Axes r)}
    (rank : RankPoint (square (pad q W e)) y) :
    ¬Determined q W (emit r y) := by
  intro det
  obtain ⟨p,n,t⟩ := rank
  let F := square (pad q W e)
  have single : ∀ᶠ z in 𝓝 y, F z = F y → z = y := by
    filter_upwards [nearby p (n (mark s))] with z h
    exact fun k => h (pad_aligned e det z k)
  obtain ⟨A,d⟩ := maximal_regular (square_smooth _) t single
  have slotsBound := count_slots d
  have big : 3 ≤ Fintype.card D := by
    unfold required at few
    split_ifs at few <;> omega
  apply orthant_obstruction s big d p n _ (pad_aligned e det)
  rwa [pad_root]

theorem exceptional_zero (live : ∀ a, a ≠ 0 → 0 < q.read a)
    (a : ContDiff ℝ ω q.read) (b : ∀ i, ContDiff ℝ ω (W i).read)
    (few : Fintype.card Ω < required (Fintype.card D)) :
    ∃ g : (D → ℂ) → ℝ, ContDiff ℝ ω g ∧ (∃ x, g x ≠ 0) ∧
      ∀ x, Determined q W x → g x = 0 := by
  have small := few
  unfold required at small
  have n : 2 ≤ Fintype.card D := by split_ifs at small <;> omega
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Drop r) by
    rw [drop_card];omega)
  have fit : Fintype.card Ω ≤ Fintype.card (Drop (root r)) := by
    rw [slots]
    split_ifs at small <;> omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le fit
  obtain ⟨g,h,w,k⟩ := rank_witness (square_analytic e a b)
  refine ⟨g,h,w,?_⟩
  intro x d
  by_contra nz
  have m := k x nz
  have t : x r ≠ 0 := Complex.normSq_pos.mp (by rw [←root_rawGauge];exact m.1)
  apply rank_not_determined s e live few m
  rw [emit_rawGauge]
  exact d.smul (by simpa)

theorem readout_failure (μ : Measure (D → ℂ)) [μ.IsAddHaarMeasure]
    (live : ∀ a, a ≠ 0 → 0 < q.read a)
    (a : ContDiff ℝ ω q.read) (b : ∀ i, ContDiff ℝ ω (W i).read)
    (few : Fintype.card Ω < required (Fintype.card D)) :
    ∀ᵐ x ∂μ, ¬ Determined q W x := by
  obtain ⟨g,h,⟨x,p⟩,k⟩ := exceptional_zero live a b few
  filter_upwards [analytic_null μ h p] with y n
  exact fun d => n (k y d)

assert_kernel_only exceptional_zero
assert_kernel_only readout_failure
end
end TetraStereo.Clar.Parity
