import TetraStereo.Replication.Cover
import TetraStereo.Replication.Amplify
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A sharp universal lower bound on the closure after adding independent scores

Slot i can use any one of its available tests. A smaller closure means
a more informative experiment. All the bounds for all numbers of slots
can be attained by the same binary indicator design.
-/
namespace Replication
open Finset
variable {X I T : Type*}

def totalScore [Fintype I] (s : I → T → X → ℝ) (t : I → T) (x : X) : ℝ :=
  ∑ i, s i (t i) x

variable [Fintype X] {c : I → ClosureOperator (Finset X)}
  {A : Finset X} {x : X}

theorem cover_bound [Fintype I] {s : I → T → X → ℝ}
    (rep : ∀ i, Realizes (s i) (c i)) (h : x ∈ cover c A) :
    Hidden (totalScore s) A x := by
  classical
  intro t
  by_contra no
  let F (i : I) := univ.filter (fun a => s i (t i) a < s i (t i) x)
  have covers : Covers F A := by
    intro a ha
    by_contra hn
    apply no
    refine ⟨a, ha, sum_le_sum ?_⟩
    intro i _
    exact le_of_not_gt fun lt => hn ⟨i, mem_filter.mpr ⟨mem_univ _, lt⟩⟩
  obtain ⟨i, hi⟩ := mem_cover.mp h F covers
  obtain ⟨a, ha, le⟩ := (rep i _ _).mp hi (t i)
  exact (mem_filter.mp ha).2.not_ge le

noncomputable def bit (d : ClosureOperator (Finset X)) (B : Finset X) (z : X) : ℝ := by
  classical
  exact if z ∈ d B then 0 else 1

omit [Fintype X] in
lemma bit_realizes (d : ClosureOperator (Finset X)) (zero : d ∅ = ∅) :
    Realizes (bit d) d := by
  classical
  intro B y
  constructor
  · intro h F
    by_contra no
    have ne : B.Nonempty := by
      rcases B.eq_empty_or_nonempty with e | n
      · rw [e, zero] at h
        exact False.elim (notMem_empty _ h)
      exact n
    have sub : B ⊆ d F := by
      intro a ha
      by_contra hn
      apply no
      refine ⟨a, ha, ?_⟩
      by_cases hi : y ∈ d F <;> simp [bit, hi, hn]
    obtain ⟨a, ha⟩ := ne
    have hi := smaller_closed sub (d.idempotent F) h
    exact no ⟨a, ha, by simp [bit, hi, sub ha]⟩
  · intro h
    obtain ⟨a, ha, le⟩ := h B
    by_contra no
    have hi : a ∈ d B := d.le_closure _ ha
    simp [bit, hi, no] at le
    exact one_pos.not_ge le

theorem bit_attains [Fintype I] (zero : ∀ i, c i ∅ = ∅) :
    Realizes (totalScore (fun i => bit (c i))) (cover c) := by
  classical
  intro A x
  constructor
  · exact cover_bound (fun i => bit_realizes (c i) (zero i))
  · intro h
    by_contra no
    obtain ⟨F, hf, misses⟩ := escape_iff.mp no
    obtain ⟨a, ha, weak⟩ := h F
    obtain ⟨i, hi⟩ := hf a ha
    apply weak.not_gt
    unfold totalScore
    refine sum_lt_sum ?_ ⟨i, mem_univ _, ?_⟩
    · intro j _
      by_cases ht : a ∈ c j (F j) <;> simp [bit, ht, misses j]
    · have ht : a ∈ c i (F i) := (c i).le_closure _ hi
      simp [bit, ht, misses i]

/-- One slot for each possible label always suffices to reach the
union of the singleton closures. -/
theorem cover_saturation (d : ClosureOperator (Finset X)) (zero : d ∅ = ∅)
    [DecidableEq X] :
    x ∈ cover (fun _ : X => d) A ↔ ∃ a ∈ A, x ∈ d {a} := by
  classical
  rw [mem_cover]
  constructor
  · intro h
    let F : X → Finset X := fun a => if a ∈ A then {a} else ∅
    obtain ⟨a, ha⟩ := h F (fun a ha => ⟨a, by simp [F, ha]⟩)
    by_cases here : a ∈ A
    · exact ⟨a, here, by simpa [F, here] using ha⟩
    · simp [F, here, zero] at ha
  · rintro ⟨a, ha, hx⟩ F h
    obtain ⟨i, hi⟩ := h a ha
    exact ⟨i, d.monotone (show {a} ≤ F i from singleton_subset_iff.mpr hi) hx⟩

#print axioms cover_bound
#print axioms bit_realizes
#print axioms bit_attains
#print axioms cover_saturation

end Replication
