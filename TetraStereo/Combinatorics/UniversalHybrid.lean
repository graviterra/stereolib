import TetraStereo.Combinatorics.UniversalGraph
import TetraStereo.Combinatorics.UniversalDecide
import TetraStereo.Combinatorics.HexagonCageAlgorithm

/-!
# A verified fast path with a general polynomial fallback

For symmetric adjacency the finite six-ring search may return a definite
answer. A positive answer with hydrogen requested has a cover and therefore
gives actual filled shells. A negative answer, including rejection by the
girth test, rules out every full realization. Unsupported instances and
asymmetric relations go to the general solver.
-/

namespace TetraStereo.Combinatorics.Universal

open HexagonStrip HexagonCage

variable {I : Type}
  (G : I → I → Prop) [DecidableEq I] [DecidableRel G]
  (atoms : List I) (hands : List (Hand I)) (capped : Bool)

section Fast

variable [Fintype I]

/-- Only the covered solver uses graph symmetry. Test it before entering
that solver, so the general interface also works on directed inputs. -/
def fast : Option Bool :=
  if ∀ i j, G i j → G j i then HexagonCage.run G atoms hands capped else none

theorem fast_iff {b : Bool} (h : fast G atoms hands capped = some b) :
    b = true ↔ ∃ p, Model G hands p ∧ (capped = true → ∃ H, Completion G p H) := by
  unfold fast at h
  split at h
  · next hs =>
      have sym : ∀ {i j}, G i j → G j i := fun {i j} => hs i j
      rw [run_correct sym h]
      constructor
      · rintro ⟨p,m,hp⟩
        refine ⟨p,m,fun hc => ?_⟩
        cases e : findCover G atoms with
        | none => simp [HexagonCage.run,e,m.girth sym] at h
        | some t =>
          exact ((capped_iff_completion m (findCover_sound sym e)).mp (hp hc)).exists
      rintro ⟨p,m,hp⟩
      refine ⟨p,m,fun hc => ?_⟩
      obtain ⟨_,hH⟩ := hp hc
      exact hH.capped m
  · contradiction

theorem fast_none_iff (full : ∀ i, i ∈ atoms) :
    fast G atoms hands capped = none ↔
      ¬ (∀ i j, G i j → G j i) ∨ (Girth G ∧ ¬ ∃ t, Cover G t) := by
  unfold fast
  split
  · next hs =>
      rw [outside_iff (fun {i j} => hs i j) full]
      exact ⟨Or.inr, fun h => h.resolve_left (fun hn => hn hs)⟩
  · next hs => simp [hs]

end Fast

def feasible : Bool :=
  decideSat (graphVars atoms) (graphFormula G atoms hands capped)

theorem feasible_iff (full : ∀ i, i ∈ atoms) :
    feasible G atoms hands capped = true ↔
      ∃ p, Model G hands p ∧ (capped = true → ∃ H, Completion G p H) := by
  rw [feasible,decideSat_iff _ _ (graphVars_full atoms full),
    graphFormula_sat_iff G atoms hands capped full]

variable [Fintype I]

def hybrid : Bool :=
  match fast G atoms hands capped with
  | some b => b
  | none => feasible G atoms hands capped

theorem hybrid_iff (full : ∀ i, i ∈ atoms) :
    hybrid G atoms hands capped = true ↔
      ∃ p, Model G hands p ∧ (capped = true → ∃ H, Completion G p H) := by
  unfold hybrid
  cases h : fast G atoms hands capped with
  | some b => exact fast_iff G atoms hands capped h
  | none => exact feasible_iff G atoms hands capped full

theorem hybrid_eq_feasible (full : ∀ i, i ∈ atoms) :
    hybrid G atoms hands capped = feasible G atoms hands capped := by
  rw [Bool.eq_iff_iff,hybrid_iff G atoms hands capped full,feasible_iff G atoms hands capped full]

assert_kernel_only feasible_iff
assert_kernel_only hybrid_iff
assert_kernel_only hybrid_eq_feasible
assert_kernel_only fast_iff
assert_kernel_only fast_none_iff

end TetraStereo.Combinatorics.Universal
