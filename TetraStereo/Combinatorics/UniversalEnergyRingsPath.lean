import TetraStereo.Combinatorics.UniversalEnergyChecked
import TetraStereo.Combinatorics.UniversalEnergyRingsAnchor

/-!
# Motion of arbitrary labelled ring systems

A single anchored atom removes translations. Only the anchored sublevel
is checked for compactness. Successful path tests refer to the original
endpoints, including their translations. The shape can be collinear.
-/
namespace TetraStereo.Combinatorics.Universal.Energy.Rings
open HexagonCage.Runtime UniversalStereo Work

variable {I : Type} [DecidableEq I] [Fintype I] (atoms : List I)
  (cs : List (Constraint I)) (p : Potential (UniversalStereo.Coord I))
  (a : I) (r : ℚ) (x y : UniversalStereo.Coord I → ℚ) (full : ∀ i, i ∈ atoms)

def pathM : Meter (Option Bool) :=
  let names := stereoVarsM atoms
  let formula := (stereoCompileM atoms cs).localOp (fun D => pinned D a)
  have h : ∀ i, i ∈ names.out := covers_coordinates atoms full
  let test := checkPathM formula.out p r names.out h (pinQ a x) (pinQ a y)
  ⟨test.out,names.steps + formula.steps + test.steps + 1⟩

def pathCost :=
  1 + atoms.length * 11 + ((stereoCompileM atoms cs).steps + 1) +
    checkedCost (pinned (UniversalStereo.compile atoms cs) a) p r (coordinates atoms)
      (covers_coordinates atoms full) (pinQ a x) (pinQ a y) + 1

def states := {z : Point I | Realizes cs (decode z) ∧ p.Defined z ∧ p.val z ≤ (r : ℝ)}

omit [Fintype I] in
include full in
theorem states_eq : states cs p r = below (UniversalStereo.compile atoms cs) p r := by
  ext z
  simp only [states,below,region,allowed,Set.mem_setOf_eq,compile_iff atoms cs z full,and_assoc]

theorem pathM_steps : (pathM atoms cs p a r x y full).steps = pathCost atoms cs p a r x y full := by
  simp only [pathM,pathCost,Meter.localOp,stereoVarsM_steps,stereoVarsM_out,stereoCompileM_out,
    checkPathM_steps]

/-- Even when the energy is not motion-invariant, the computation decides
motion in the specified pinned slice, under the compactness guard. -/
theorem pathM_pinned :
    Verdict (below (pinned (UniversalStereo.compile atoms cs) a) p r)
      (realPoint (pinQ a x)) (realPoint (pinQ a y)) (pathM atoms cs p a r x y full).out := by
  simp only [pathM,Meter.localOp,stereoVarsM_out,stereoCompileM_out]
  exact (checkPathM_spec ..).1

def slice := {z ∈ states cs p r | decode z a = 0}

omit [Fintype I] in
include full in
theorem slice_eq :
    slice cs p a r = below (pinned (UniversalStereo.compile atoms cs) a) p r := by
  ext z
  rw [below_pinned,← states_eq atoms cs p r full]
  rfl

theorem pathM_spec (inv : Invariant cs p) :
    (match (pathM atoms cs p a r x y full).out with
     | none => ¬ IsCompact (slice cs p a r)
     | some b => IsCompact (slice cs p a r) ∧
       (b = true ↔ JoinedIn (states cs p r) (realPoint x) (realPoint y))) ∧
    (pathM atoms cs p a r x y full).steps = pathCost atoms cs p a r x y full := by
  refine ⟨?_,pathM_steps ..⟩
  have h := pathM_pinned atoms cs p a r x y full
  rw [slice_eq atoms cs p a r full,states_eq atoms cs p r full,
    ← pin_path_iff atoms cs p a r x y full inv]
  cases e : (pathM atoms cs p a r x y full).out <;> rw [e] at h <;> exact h

assert_kernel_only pathM_steps
assert_kernel_only pathM_pinned
assert_kernel_only pathM_spec
end TetraStereo.Combinatorics.Universal.Energy.Rings
