import TetraStereo.Combinatorics.UniversalMolClarAffinityRoutePatch

/-! # Factoring the sums over all partial transcripts on distinct copies -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {T V Z R : Type*} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype Z]
  {pad : Z} {ok : (V → Z → R) → Prop} {L : (T × V → Z) → T × V → Z → R}
  {k : ℕ} {A B : T × V → Bool} {y : T × V → Z} {F G : T × V → Z → R}

/-- Restriction to one copy of a system. -/
def lane {T V X : Type*} (u : T × V → X) (i : T) (j : V) := u (i,j)

/-- Products of admissible actions, with no independence requirement
on the rules that select them at each stage. -/
def parallel (T : Type*) {V Z R : Type*} (ok : (V → Z → R) → Prop) (F : T × V → Z → R) :=
  ∀ i, ok (lane F i)

omit [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype Z] in
theorem lane_report (pad : Z) (A : T × V → Bool) (y : T × V → Z) (i : T) :
    report pad (lane A i) (lane y i) = lane (report pad A y) i := rfl

theorem product_segment {M : Type*} [CommSemiring M] (pad : Z) (A : T × V → Bool)
    (y : T × V → Z) (f : T → (V → Z) → M) :
    (∑ z ∈ Batch.segment pad A y, ∏ i, f i (lane z i)) =
      ∏ i, ∑ t ∈ Batch.segment pad (lane A i) (lane y i), f i t := by
  simp only [Batch.segment,sum_filter]
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.curry T V Z)
  intro z
  change _ = ∏ i, if report pad (lane A i) (lane z i) = lane y i then f i (lane z i) else 0
  by_cases e : report pad A z = y
  · simp only [lane_report,e,if_true]
  obtain ⟨⟨i,j⟩,h⟩ := Function.ne_iff.mp e
  rw [if_neg e]
  exact (prod_eq_zero (mem_univ i) (if_neg fun q => h (congrFun q j))).symm

assert_kernel_only product_segment

end
end TetraStereo.Clar.Affinity.Route
