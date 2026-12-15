import TetraStereo.Combinatorics.UniversalContactCriterion

/-!
# Finite contact families need no compactness assumption

A nonempty locally feasible domain closed under pointwise maxima admits
one tuple carrying every individually attainable contact bit. Start at
any locally feasible point. Each contact can require at most one new
witness, since one of its two permissions already holds. Taking the
pointwise maximum preserves every permission obtained so far.

This tuple need not be greatest. The proof applies also to open and
unbounded domains and requires no finiteness assumption on the ambient
coordinate type for the sufficiency direction.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Coupled
open Set

variable {I E : Type} {D : Set (I → ℝ)}

def FiniteUniform (D : Set (I → ℝ)) :=
  ∀ (w : I → ℝ) (E : Type) [Finite E] (key : E → I) (C : E → Band),
    (∃ x b, Works D w key C x b) →
    ∃ z, ∀ b, (∃ x, Works D w key C x b) → Works D w key C z b

section
variable (D) (w : I → ℝ) (key : E → I) (C : E → Band)

private theorem keep {x y : I → ℝ} (le : x ≤ y) (hy : y ∈ Local D w key C)
    (e : E) {p : Bool} (h : (C e).Fits (x (key e)) p) :
    (C e).Fits (y (key e)) p := by
  obtain ⟨_,fit⟩ := hy.2.2 e
  exact (C e).transfer (le _) h fit

private theorem collect (j : MaxClosed D) (ne : (Local D w key C).Nonempty)
    (es : Finset E) :
    ∃ z ∈ Local D w key C, ∀ e ∈ es, ∀ p, (∃ x ∈ Local D w key C,
      (C e).Fits (x (key e)) p) → (C e).Fits (z (key e)) p := by
  classical
  induction es using Finset.induction_on with
  | empty => exact ⟨ne.choose,ne.choose_spec,by simp⟩
  | @insert e es _ ih =>
    obtain ⟨z,hz,carry⟩ := ih
    obtain ⟨p,hp⟩ := hz.2.2 e
    by_cases opp : ∃ x ∈ Local D w key C, (C e).Fits (x (key e)) (!p)
    · obtain ⟨x,hx,hq⟩ := opp
      have joint := max_local D w key C j z hz x hx
      refine ⟨z ⊔ x,joint,?_⟩
      intro f hf a hit
      rcases Finset.mem_insert.mp hf with rfl|mem
      · rcases (show a = p ∨ a = !p by cases a <;> cases p <;> decide) with rfl|rfl
        · exact keep D w key C le_sup_left joint _ hp
        exact keep D w key C le_sup_right joint _ hq
      exact keep D w key C le_sup_left joint f (carry f mem a hit)
    refine ⟨z,hz,?_⟩
    intro f hf a hit
    rcases Finset.mem_insert.mp hf with rfl|mem
    · rcases (show a = p ∨ a = !p by cases a <;> cases p <;> decide) with rfl|rfl
      · exact hp
      exact (opp hit).elim
    exact carry f mem a hit

theorem finite_simultaneous [Finite E] (j : MaxClosed D) (ne : (Local D w key C).Nonempty) :
    ∃ z ∈ Local D w key C, ∀ e p, (∃ x ∈ Local D w key C,
      (C e).Fits (x (key e)) p) ↔ (C e).Fits (z (key e)) p := by
  letI := Fintype.ofFinite E
  obtain ⟨z,hz,carry⟩ := collect D w key C j ne Finset.univ
  exact ⟨z,hz,fun e p => ⟨carry e (Finset.mem_univ e) p,fun fit => ⟨z,hz,fit⟩⟩⟩

end

theorem finite_uniform_of_max (j : MaxClosed D) : FiniteUniform D := by
  rintro w E _ key C ⟨x,b,hx,cap,ok⟩
  have hit : (Local D w key C).Nonempty := ⟨x,hx,cap,fun e => ⟨b e,ok e⟩⟩
  obtain ⟨z,hz,all⟩ := finite_simultaneous D w key C j hit
  refine ⟨z,?_⟩
  rintro a ⟨y,hy,le,fit⟩
  exact ⟨hz.1,hz.2.1,fun e =>
    (all e (a e)).mp ⟨y,⟨hy,le,fun f => ⟨a f,fit f⟩⟩,fit e⟩⟩

theorem finite_criterion [Finite I] (bound : ∀ x ∈ D, ∀ i, x i < 4) :
    FiniteUniform D ↔ MaxClosed D :=
  ⟨fun u => probes_imply_max bound (fun w C => u w I id C),finite_uniform_of_max⟩

assert_kernel_only finite_simultaneous
assert_kernel_only finite_uniform_of_max
assert_kernel_only finite_criterion

end TetraStereo.Combinatorics.Universal.Flip.Fan.Coupled
