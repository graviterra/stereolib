import TetraStereo.Engine.RingRotorSplitLadderIntegral

/-! # Detect all zeros at once with any disjoint family of pairs of probes -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open Mesh
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  (E : ScoreCurve μ) {s t : ℝ} {l r : ι → ℝ}

structure Probes (s t : ℝ) (l r : ι → ℝ) : Prop where
  lt : ∀ i, l i < r i
  inside : ∀ i, Ioo (l i) (r i) ⊆ Ioo s t
  apart : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))

def opposite (l r : ι → ℝ) (ω : Ω) : Finset ι :=
  Finset.univ.filter fun i => E.Z (l i) ω * E.Z (r i) ω < 0

def covered (s t : ℝ) (l r : ι → ℝ) (ω : Ω) :=
  ∃ z : ι → ℝ,
    (∀ i ∈ E.opposite l r ω, z i ∈ Ioo (l i) (r i) ∧ E.Z (z i) ω = 0) ∧
    Set.InjOn z (E.opposite l r ω) ∧
    ∀ x ∈ Ioo s t, E.Z x ω = 0 → ∃ i ∈ E.opposite l r ω, z i = x

def shortfall (s t : ℝ) (l r : ι → ℝ) :=
  {ω | ((E.opposite l r ω).card : ℝ≥0∞) < E.zeroCount s t ω}

theorem detect (p : Probes s t l r) (ω : Ω) :
    ((E.opposite l r ω).card : ℝ≥0∞) ≤ E.zeroCount s t ω ∧
    (ω ∉ E.shortfall s t l r → E.covered s t l r ω) := by
  classical
  have hi (i) (he : i ∈ E.opposite l r ω) :
      ∃ x ∈ Ioo (l i) (r i), E.Z x ω = 0 := by
    have hh := (Finset.mem_filter.mp he).2
    rcases mul_neg_iff.mp hh with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact intermediate_value_Ioo' (p.lt i).le (E.Z_continuous ω).continuousOn ⟨hy,hx⟩
    · exact intermediate_value_Ioo (p.lt i).le (E.Z_continuous ω).continuousOn ⟨hx,hy⟩
  choose! z hz h0 using hi
  have hin : Set.InjOn z (E.opposite l r ω) := by
    intro i hi j hj hij
    by_contra h
    exact Set.disjoint_left.mp (p.apart h) (hz i hi) (hij.symm ▸ hz j hj)
  let A := (E.opposite l r ω).image z
  have ha : ∀ x ∈ A, x ∈ Ioo s t ∧ E.Z x ω = 0 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨p.inside i (hz i hi),h0 i hi⟩
  have hc : A.card = (E.opposite l r ω).card := Finset.card_image_of_injOn hin
  constructor
  · exact le_iSup_of_le A (le_iSup_of_le ha (by rw [hc]))
  · intro hh
    refine ⟨z,fun i h => ⟨hz i h,h0 i h⟩,hin,?_⟩
    intro x hx hx'
    apply Finset.mem_image.mp
    by_contra hf
    apply hh
    have hb : ∀ y ∈ insert x A, y ∈ Ioo s t ∧ E.Z y ω = 0 := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|h
      · exact ⟨hx,hx'⟩
      · exact ha y h
    change _ < E.zeroCount s t ω
    refine lt_of_lt_of_le ?_ (le_iSup_of_le (insert x A) (le_iSup_of_le hb le_rfl))
    rw [Finset.card_insert_of_notMem hf,hc]
    exact_mod_cast Nat.lt_succ_self _

assert_kernel_only detect
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
