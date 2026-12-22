import TetraStereo.Replication.Basis
import Mathlib.Data.Fintype.Card

/-!
# A product of closure operators indexed by the independent slots

A candidate escapes if the opponents admit a cover by pieces, one per
slot, so that the candidate escapes on every assigned piece.
-/
noncomputable section
namespace Replication
open Finset

variable {X I J : Type*}

def Covers (F : I → Finset X) (A : Finset X) : Prop :=
  ∀ a ∈ A, ∃ i, a ∈ F i

variable [Fintype X]

def unavoidable (c : I → ClosureOperator (Finset X)) (A : Finset X) (x : X) : Prop :=
  ∀ F : I → Finset X, Covers F A → ∃ i, x ∈ c i (F i)

def coverPool (c : I → ClosureOperator (Finset X)) (A : Finset X) : Finset X := by
  classical
  exact univ.filter (unavoidable c A)

variable {c : I → ClosureOperator (Finset X)} {A : Finset X} {x y : X}

lemma mem_coverPool : x ∈ coverPool c A ↔ unavoidable c A x := by
  classical
  simp [coverPool]

def cover (c : I → ClosureOperator (Finset X)) : ClosureOperator (Finset X) :=
  ClosureOperator.mk' (coverPool c)
    (by
      intro A B ab x hx
      exact mem_coverPool.mpr (fun F h => mem_coverPool.mp hx F fun a ha => h a (ab ha)))
    (by
      intro A x hx
      apply mem_coverPool.mpr
      intro F h
      obtain ⟨i, hi⟩ := h x hx
      exact ⟨i, (c i).le_closure _ hi⟩)
    (by
      intro A x hx
      apply mem_coverPool.mpr
      intro F h
      have enlarged : Covers (fun i => c i (F i)) (coverPool c A) :=
        fun _ hy => mem_coverPool.mp hy F h
      obtain ⟨i, hi⟩ := mem_coverPool.mp hx _ enlarged
      rw [(c i).idempotent] at hi
      exact ⟨i, hi⟩)

lemma mem_cover : x ∈ cover c A ↔ unavoidable c A x := mem_coverPool

theorem escape_iff : x ∉ cover c A ↔
    ∃ F : I → Finset X, Covers F A ∧ ∀ i, x ∉ c i (F i) := by
  rw [mem_cover]
  constructor
  · intro n
    obtain ⟨F, h⟩ := not_forall.mp n
    obtain ⟨a, b⟩ := Classical.not_imp.mp h
    exact ⟨F, a, fun i hi => b ⟨i, hi⟩⟩
  · rintro ⟨F, h, hn⟩ m
    obtain ⟨i, hi⟩ := m F h
    exact hn i hi

theorem cover_one (d : ClosureOperator (Finset X)) :
    cover (fun _ : Unit => d) = d := by
  apply ClosureOperator.ext
  intro A
  apply Finset.ext
  intro x
  rw [mem_cover]
  constructor
  · intro h
    obtain ⟨_, hx⟩ := h (fun _ => A) (fun _ ha => ⟨(), ha⟩)
    exact hx
  · intro h F hf
    have sub : A ⊆ F () := by
      intro a ha
      obtain ⟨i, hi⟩ := hf a ha
      exact hi
    exact ⟨(), d.monotone (show A ≤ F () from sub) h⟩

/-- Flatten the inner and outer experiments. For identical slots the numbers
of slots multiply. The slot types need not be finite. -/
theorem cover_flatten (d : I → J → ClosureOperator (Finset X)) :
    cover (fun i => cover (d i)) = cover (fun k : I × J => d k.1 k.2) := by
  classical
  apply ClosureOperator.ext
  intro A
  apply Finset.ext
  intro x
  rw [mem_cover, mem_cover]
  constructor
  · intro h F hf
    let G (i : I) := univ.filter fun a => ∃ j, a ∈ F (i,j)
    have hG : Covers G A := by
      intro a ha
      obtain ⟨⟨i,j⟩, hak⟩ := hf a ha
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, j, hak⟩⟩
    obtain ⟨i, hi⟩ := h _ hG
    obtain ⟨j, hj⟩ := (mem_cover.mp hi) (fun j => F (i,j))
      (fun _ ha => (mem_filter.mp ha).2)
    exact ⟨(i,j), hj⟩
  · intro h G hg
    by_contra no
    have each (i : I) := escape_iff.mp (show x ∉ cover (d i) (G i) from fun hi => no ⟨i,hi⟩)
    let F (i : I) := Classical.choose (each i)
    have facts (i : I) := Classical.choose_spec (each i)
    have hf : Covers (fun k : I × J => F k.1 k.2) A := by
      intro a ha
      obtain ⟨i, hi⟩ := hg a ha
      obtain ⟨j, hj⟩ := (facts i).1 a hi
      exact ⟨(i,j), hj⟩
    obtain ⟨⟨i,j⟩, bad⟩ := h _ hf
    exact (facts i).2 j bad

theorem cover_empty (zero : ∀ i, c i ∅ = ∅) : cover c ∅ = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x
  apply escape_iff.mpr
  refine ⟨fun _ => ∅, fun a ha => False.elim (notMem_empty _ ha), ?_⟩
  intro i
  rw [zero]
  exact notMem_empty _

variable [DecidableEq X]

lemma cover_insertion {F : I → Finset X} (hf : Covers F A)
    (miss : ∀ i, x ∉ c i (F i)) (new : x ∈ cover c (insert y A))
    (i : I) : x ∈ c i (insert y (F i)) := by
  classical
  let G := fun j => if j = i then insert y (F j) else F j
  have hg : Covers G (insert y A) := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨i, by simp [G]⟩
    obtain ⟨j, hj⟩ := hf a ha
    refine ⟨j, ?_⟩
    by_cases e : j = i
    · rw [show G j = insert y (F j) from if_pos e]
      exact mem_insert_of_mem hj
    · rwa [show G j = F j from if_neg e]
  obtain ⟨j, hj⟩ := mem_cover.mp new G hg
  by_cases e : j = i
  · subst j
    simpa [G] using hj
  · rw [show G j = F j from if_neg e] at hj
    exact False.elim (miss j hj)

/-- Just one anti-exchange slot suffices for the entire product. -/
theorem cover_antiExchange (i : I) (ae : AntiExchange (c i)) :
    AntiExchange (cover c) := by
  intro A x y nx _ xy yx
  obtain ⟨F, hf, miss⟩ := escape_iff.mp nx
  have h := cover_insertion hf miss xy
  have miss' (j : I) : y ∉ c j (F j) := by
    intro hy
    have sub : insert y (F j) ⊆ c j (F j) :=
      insert_subset hy ((c j).le_closure _)
    exact miss j (smaller_closed sub ((c j).idempotent _) (h j))
  exact ae (miss i) (miss' i) (h i) (cover_insertion hf miss' yx i)

#print axioms escape_iff
#print axioms cover_flatten
#print axioms cover_antiExchange

end Replication
