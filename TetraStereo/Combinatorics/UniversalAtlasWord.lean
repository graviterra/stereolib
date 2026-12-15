import TetraStereo.Combinatorics.UniversalAtlasCheck
import TetraStereo.Combinatorics.UniversalAtlasSegment
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# One orientation reference for a whole list of constraints

The first hand, when present, must itself have nonzero volume. Its
self-pair checks this. Every other hand is compared with this same
reference, which can hold in at most one of the two orientations.
Consequently these pair checks already enforce one common choice.

We charge one fixed-size predicate per visited cell in each traversal
and one control step per cell, plus termination and composition. This
includes the full suffix in the reference search. The segment check is
one fixed template here, with a separate arithmetic refinement.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip HexagonCage.Runtime

variable {I : Type} (D : I → I → ℚ)

private def isHand : Constraint I → Bool
  | .hand _ _ _ _ _ => true
  | _ => false

private def againstQ (ref : Option (Constraint I)) : Constraint I → Bool
  | .bond i j b | .nonbond i j b => bondQ D i j b
  | .dot i x j b => dotQ D i x j b
  | .bend i x j b => bendQ D i x j b
  | .alkene l a b r g => alkeneQ D l a b r g
  | .disjoint a b c d => separatedQ D a b c d
  | .hand y a b c t =>
    match ref with
    | some (.hand x i j k s) => handQ D x i j k s y a b c t
    | _ => false

def wordM (cs : List (Constraint I)) : Meter Bool :=
  (first cs fun c => unitOp (isHand c)).next fun ref =>
    forAll cs fun c => unitOp (againstQ D ref c)

theorem wordM_steps (cs : List (Constraint I)) :
    (wordM D cs).steps = 4*cs.length+3 := by
  simp only [wordM,Meter.next,first,forAll,unitOp,cells_const,loop]
  ring

variable {D} {p : I → V} {r c : Constraint I}

private theorem isHand_iff (c : Constraint I) : isHand c = true ↔ ¬ IsMetric c := by
  cases c <;> simp [isHand,IsMetric]

variable (h : ∀ i j, ‖p i-p j‖^2 = (D i j:ℝ))
include h

private theorem metric_against (ref : Option (Constraint I)) (m : IsMetric c) :
    againstQ D ref c = true ↔ c.Holds p := by
  cases c with
  | bond i j b | nonbond i j b => exact bondQ_iff h i j b
  | dot i x j b => exact dotQ_iff h i x j b
  | bend i x j b => exact bendQ_iff h i x j b
  | alkene l a b r g => exact alkeneQ_iff h l a b r g
  | disjoint a b c d => exact separatedQ_iff h a b c d
  | hand => exact False.elim m

private theorem hands_against (hr : ¬ IsMetric r) (hc : ¬ IsMetric c) :
    againstQ D (some r) c = true ↔
      (r.Holds p ∧ c.Holds p) ∨ (r.Holds (-p) ∧ c.Holds (-p)) := by
  cases r <;> simp only [IsMetric] at hr <;> try exact (hr trivial).elim
  cases c <;> simp only [IsMetric] at hc <;> try exact (hc trivial).elim
  exact handQ_iff h _ _ _ _ _ _ _ _ _ _

private theorem oriented_against (hr : ¬ IsMetric r) (ok : r.Holds p) (c : Constraint I) :
    againstQ D (some r) c = true ↔ c.Holds p := by
  by_cases m : IsMetric c
  · exact metric_against h _ m
  rw [hands_against h hr m]
  simp only [ok,exclusive hr ok,true_and,false_and,or_false]

theorem wordM_iff (cs : List (Constraint I)) :
    (wordM D cs).out = true ↔ (∀ c ∈ cs, c.Holds p) ∨ (∀ c ∈ cs, c.Holds (-p)) := by
  change cs.all (againstQ D (cs.find? isHand)) = true ↔ _
  rw [List.all_eq_true]
  cases ref : cs.find? isHand with
  | none =>
    have met (c) (mem : c ∈ cs) : IsMetric c :=
      by_contra fun neg => List.find?_eq_none.mp ref c mem ((isHand_iff c).mpr neg)
    constructor
    · exact fun ok => .inl fun c mem => (metric_against h none (met c mem)).mp (ok c mem)
    rintro (ok | ok) c mem
    · exact (metric_against h _ (met c mem)).mpr (ok c mem)
    exact (metric_against h _ (met c mem)).mpr ((metric_neg (met c mem) p).mp (ok c mem))
  | some r =>
    have mem := List.mem_of_find?_eq_some ref
    have hr := (isHand_iff r).mp (List.find?_some ref)
    have hn (i j) : ‖(-p) i-(-p) j‖^2 = (D i j:ℝ) := (neg_distance p i j).trans (h i j)
    constructor
    · intro ok
      rcases (hands_against h hr hr).mp (ok r mem) with pos | neg
      · exact .inl fun c hc => (oriented_against h hr pos.1 c).mp (ok c hc)
      exact .inr fun c hc => (oriented_against hn hr neg.1 c).mp (ok c hc)
    rintro (ok | ok) c hc
    · exact (oriented_against h hr (ok r mem) c).mpr (ok c hc)
    exact (oriented_against hn hr (ok r mem) c).mpr (ok c hc)

assert_kernel_only wordM_steps
assert_kernel_only wordM_iff
end TetraStereo.Combinatorics.UniversalStereo.Atlas
