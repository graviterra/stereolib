import TetraStereo.Combinatorics.UniversalBinaryOnline
import TetraStereo.Combinatorics.UniversalStereoExample

/-!
# One fixed circuit for three requests about four sites

Duplicate the single extra reading in each separate request. All inputs
then have nine rows with five-bit channels and use the same nine keys.
The geometric theorem gives the three outputs via the circuit semantics.
Only the small controls at the end execute here. The four-site projection
is not expanded by this file.
-/
namespace TetraStereo.Combinatorics.Universal.Binary.Demo
open UniversalStereo UniversalStereo.Example

def joint := cis :: gap :: shape
def keys := joint.map key

theorem joint_width : InputWidth 5 joint := by
  simp only [InputWidth, joint, shape, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, Fits]
  decide +kernel

private theorem run (a b : Constraint Atom) (ha : a ∈ joint) (hb : b ∈ joint) :
    ((answer atoms keys 5 (a::b::shape)).out = true ↔ ∃ p, Realizes (a::b::shape) p) ∧
    (answer atoms keys 5 (a::b::shape)).steps = total 5 9 9 (program atoms keys) := by
  have sub : ∀ c ∈ a::b::shape, c ∈ joint := by
    intro c m
    rcases List.mem_cons.mp m with rfl|m
    · exact ha
    rcases List.mem_cons.mp m with rfl|m
    · exact hb
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
  exact answer_spec atoms List.mem_finRange keys (a::b::shape)
    (fun c m => List.mem_map.mpr ⟨c,sub c m,rfl⟩)
    ⟨joint_width.1, fun c m => joint_width.2 c (sub c m)⟩

private theorem duplicate {a : Constraint Atom} (h : ∃ p, Realizes (a::shape) p) :
    ∃ p, Realizes (a::a::shape) p := by
  obtain ⟨p, hi, sat⟩ := h
  exact ⟨p, hi, List.forall_mem_cons.mpr ⟨sat a (by simp), sat⟩⟩

private theorem has_cis : cis ∈ joint := List.mem_cons_self
private theorem has_gap : gap ∈ joint := List.mem_cons_of_mem _ List.mem_cons_self

theorem three_answers :
    (answer atoms keys 5 (cis::cis::shape)).out = true ∧
    (answer atoms keys 5 (gap::gap::shape)).out = true ∧
    (answer atoms keys 5 joint).out = false := by
  obtain ⟨c,g,bad⟩ := common_realization_failure
  have full : ∀ i, i ∈ atoms := List.mem_finRange
  refine ⟨(run cis cis has_cis has_cis).1.mpr (duplicate ((solve_iff _ _ full).mp c)),
    (run gap gap has_gap has_gap).1.mpr (duplicate ((solve_iff _ _ full).mp g)), ?_⟩
  rw [← Bool.not_eq_true]
  intro yes
  obtain ⟨p,h⟩ := (run cis gap has_cis has_gap).1.mp yes
  exact (rejected_iff _ _ full).mp bad p h

theorem same_cost :
    (answer atoms keys 5 (cis::cis::shape)).steps = (answer atoms keys 5 joint).steps ∧
    (answer atoms keys 5 (gap::gap::shape)).steps = (answer atoms keys 5 joint).steps ∧
    (answer atoms keys 5 joint).steps = total 5 9 9 (program atoms keys) := by
  have cost := (run cis gap has_cis has_gap).2
  exact ⟨(run cis cis has_cis has_cis).2.trans cost.symm,
    (run gap gap has_gap has_gap).2.trans cost.symm, cost⟩

assert_kernel_only joint_width
assert_kernel_only three_answers
assert_kernel_only same_cost

/- Executable controls. Bond and nonbond labels share a key. Strict
ties arrive in both orders. The third key has no incoming observation. -/
private def distance : Constraint Atom := .bond 0 1 {}
private def product : Constraint Atom := .dot 0 1 2 {}
private def ties : List (Constraint Atom) :=
  [.bond 0 1 (.closed 2 4),
   .dot 0 1 2 ⟨some (-7/3), some (-3/2), true, false⟩,
   .nonbond 0 1 ⟨some 2, some 4, true, true⟩,
   .dot 0 1 2 ⟨some (-7/3), some (-3/2), false, true⟩]

private def observe (k : Constraint Atom) : List ℚ :=
  let r := (bankIndexed 5 [distance, product, key cis] ties).out
  [.active, .mode false, .value false, .mode true, .value true].map
    fun p => (r (.inr (k,p))).read

#guard observe distance == [1, -1, 2, -1, 4]
#guard observe product == [1, -1, -7/3, -1, -3/2]
#guard observe (key cis) == [0, 0, 0, 0, 0]
#guard (Fraction.times (Fraction.encode (-5/7)) (Fraction.encode 0)).out.read == 0

private def signTest : Formula Unit :=
  let x := Expr.var ()
  .and (.lt (x * 2) 0) (.and (.eq (x*x) 4) (.not (.le 0 x)))

#guard (Binary.check (fun _ => Fraction.encode (-2)) signTest).out
#guard !(Binary.check (fun _ => Fraction.encode 2) signTest).out
#guard (answer ([] : List Empty) [] 5 []).out

end TetraStereo.Combinatorics.Universal.Binary.Demo
