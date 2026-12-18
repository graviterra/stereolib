import TetraStereo.Combinatorics.UniversalMolClarParityDecision

/-! # Adaptive queries cannot improve the pointwise generic bound

Each node reads a single exact intensity in the same labelled
basis. The lower bound is simultaneous over all decision trees
and counts distinct entries on the actual path. A fixed list
attains it.
-/
namespace TetraStereo.Clar.Matching
open Finset Metric Filter MeasureTheory Frame Comparison Parity
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}

def readings (x : UnitState E) (i : Bits I) := Complex.normSq (amp x i)

def TranscriptUnique (T : Plan (Bits I)) (x : UnitState E) :=
  ∀ y : UnitState E,
    Plan.record (readings x) T = Plan.record (readings y) T → Aligned (amp x) (amp y)

theorem transcript_iff (T : Plan (Bits I)) (x : UnitState E) :
    TranscriptUnique T x ↔ UniqueState (Plan.visited (readings x) T) x := by
  unfold TranscriptUnique UniqueState
  exact forall_congr' fun y => imp_congr_left (Plan.record_iff (readings x) (readings y) T)

theorem transcript_list (A : Finset (Bits I)) (x : UnitState E) :
    TranscriptUnique (Plan.fixed A.toList) x ↔ UniqueState A x := by
  rw [transcript_iff,Plan.fixed_visited]
  simp

theorem adaptive_lower (c : Chart E) (μ : Measure (carrier E)) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ.toSphere, ∀ T : Plan (Bits I), TranscriptUnique T x →
      required (Fintype.card (Drawing E)) ≤ (Plan.visited (readings x) T).card := by
  obtain ⟨U,_,_,full,miss⟩ := all_smaller_open c
  filter_upwards [full μ] with x p
  intro T h
  exact le_of_not_gt fun few =>
    (ambiguous_iff x).mp (miss x p _ few) ((transcript_iff T x).mp h)

def AdaptiveSharp (E : I → I → Prop) (m : ℕ) :=
  ∃ T : Plan (Bits I), (∀ x : UnitState E, (Plan.record (readings x) T).length = m) ∧
    ∀ μ : Measure (carrier E), ∀ [μ.IsAddHaarMeasure], ∀ᵐ x ∂μ.toSphere,
      TranscriptUnique T x ∧ ∀ S : Plan (Bits I), TranscriptUnique S x →
        m ≤ (Plan.visited (readings x) S).card

theorem Sharp.adaptive {m : ℕ} (h : Sharp E m) : AdaptiveSharp E m := by
  obtain ⟨A,s,g⟩ := h
  refine ⟨Plan.fixed A.toList,fun x => ?_,?_⟩
  · rw [Plan.fixed_length,length_toList,s]
  intro μ _
  filter_upwards [g μ] with x u
  refine ⟨(transcript_list A x).mpr u.1,fun T p => ?_⟩
  exact le_of_not_gt fun few =>
    (ambiguous_iff x).mp (u.2 _ few) ((transcript_iff T x).mp p)

theorem adaptive_sharp {B : Finset Point} {c : Chart E} (h : Hex.Solid c B) :
    AdaptiveSharp E (required (Fintype.card (Drawing E))) := (sharp_generic h).adaptive

assert_kernel_only adaptive_lower
assert_kernel_only adaptive_sharp
end
end TetraStereo.Clar.Matching

namespace TetraStereo.Clar
open scoped Classical

theorem Patch28.adaptivePanel : Matching.AdaptiveSharp Patch28.G.edge 67 :=
  Patch28.sharpPanel.adaptive

theorem Patch50.adaptivePanel : Matching.AdaptiveSharp Patch50.G.edge 1359 :=
  Patch50.sharpPanel.adaptive

assert_kernel_only Patch28.adaptivePanel
assert_kernel_only Patch50.adaptivePanel
end TetraStereo.Clar
