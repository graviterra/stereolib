import TetraStereo.Combinatorics.UniversalContactSup
import TetraStereo.Combinatorics.UniversalContactLower
import TetraStereo.Combinatorics.UniversalContactFinite

/-!
# The exact parameter criterion for any family of contacts

At a readable coordinate use a probe for each supplied tuple. The
opposite bit requires a parameter at least as large as the supplied
one. A simultaneous witness must dominate every supplied value at
that coordinate and hence attain the supremum. The converse uses
closedness of the bands, without a compactness assumption on the
domain. The quantifier over contact families can be infinite.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Coupled
open Set

variable {I : Type} {D : Set (I → ℝ)}

theorem attains_of_uniform (u : Uniform D) : Attains D := by
  classical
  intro A sub ne s lub
  let E := A × {i // s i < 4}
  let key : E → I := fun e => e.2.val
  let C : E → Band := fun e => lower (s (key e)) e.2.property (e.1.val (key e))
  let word (v : I → ℝ) (e : E) := decide (v (key e) < e.1.val (key e))
  have test (v) (le : v ≤ s) (e : E) (p : Bool) :
      (C e).Fits (v (key e)) p ↔ p = true ∨ e.1.val (key e) ≤ v (key e) :=
    lower_fits (le _) (lub.le e.1.property _) e.2.property p
  have works (v) (hv : v ∈ A) : Works D s key C v (word v) := by
    refine ⟨sub hv,lub.le hv,fun e => (test v (lub.le hv) e _).mpr ?_⟩
    exact (lt_or_ge (v (key e)) (e.1.val (key e))).imp (fun h => decide_eq_true h) id
  obtain ⟨x,hx⟩ := ne
  obtain ⟨z,all⟩ := u s E key C ⟨x,_,works x hx⟩
  obtain ⟨hz,le,_⟩ := all _ ⟨x,works x hx⟩
  refine ⟨z,hz,le,fun i hi => le_antisymm (le i) (lub.bound i ?_)⟩
  intro y hy
  let e : E := (⟨y,hy⟩,⟨i,hi⟩)
  have fit := (all _ ⟨y,works y hy⟩).2.2 e
  have no : word y e ≠ true := fun b => (lt_irrefl (y i)) (of_decide_eq_true b)
  exact ((test z le e _).mp fit).resolve_left no

theorem arbitrary_criterion : Uniform D ↔ Attains D :=
  ⟨attains_of_uniform,uniform_of_attains⟩

theorem bounded_criterion (bound : ∀ i, ∃ r < (4:ℝ), ∀ x ∈ D, x i ≤ r) :
    Uniform D ↔ ∀ A ⊆ D, A.Nonempty → ∀ s, Supremum A s → s ∈ D := by
  rw [arbitrary_criterion]
  constructor
  · intro att A sub ne s lub
    obtain ⟨z,hz,_,eq⟩ := att A sub ne s lub
    have zs : z = s := by
      funext i
      obtain ⟨r,lt,up⟩ := bound i
      exact eq i ((lub.bound i (fun x hx => up x (sub hx))).trans_lt lt)
    exact zs ▸ hz
  intro closed A sub ne s lub
  exact ⟨s,closed A sub ne s lub,le_rfl,fun _ _ => rfl⟩

assert_kernel_only attains_of_uniform
assert_kernel_only arbitrary_criterion
assert_kernel_only bounded_criterion
end TetraStereo.Combinatorics.Universal.Flip.Fan.Coupled
