import TetraStereo.Combinatorics.UniversalMolResonanceIsolateGraph
import TetraStereo.Combinatorics.UniversalMolResonanceReconstruction

/-!
# Comparing signed expansions with different lists of allowed drawings

The lists may have unrelated indexing types. Within each list the
matchings are distinct. Only the zero pattern of the amplitude vector is needed to find which
drawings occur with nonzero coefficient, hence all common strings.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Isolate
open Equiv Finset Rebuild

variable {I T U : Type*} [Fintype I] [DecidableEq I] [Fintype T] [Fintype U]
    {E : I → I → Prop} [DecidableRel E] {P : T → Perm I} {Q : U → Perm I}
    {a : T → ℝ} {b : U → ℝ}

theorem active (h : Sparse E) (left : ∀ t, Allowed E (P t)) (inj : Function.Injective P)
    (right : ∀ u, Allowed E (Q u))
    (same : ∀ z w, (∑ t, a t * amp (P t) z w) = 0 ↔ (∑ u, b u * amp (Q u) z w) = 0)
    (t : T) (ht : a t ≠ 0) : ∃ u, b u ≠ 0 ∧ Q u = P t := by
  obtain ⟨z,hz⟩ := isolate E (P t) (peelable E h _ (left t))
  by_contra neg
  have zero (u : U) : b u * amp (Q u) z (z ∘ P t) = 0 := by
    by_cases e : b u = 0
    · rw [e,zero_mul]
    have ne : z ∘ P t ≠ z ∘ Q u := fun eq => neg ⟨u,e,hz _ (right u) eq⟩
    simp [amp,ne]
  have distinct (i : T) (_ : i ∈ univ) (ne : i ≠ t) :
      a i * amp (P i) z (z ∘ P t) = 0 := by
    have diff : z ∘ P t ≠ z ∘ P i := fun eq => ne (inj (hz _ (left i) eq))
    simp [amp,diff]
  have bad := (same z (z ∘ P t)).mpr (sum_eq_zero (fun u _ => zero u))
  rw [sum_eq_single t distinct (by simp)] at bad
  rw [amp,if_pos rfl] at bad
  exact mul_ne_zero ht (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) bad

theorem shared_unique (h : Sparse E) (left : ∀ t, Allowed E (P t))
    (right : ∀ u, Allowed E (Q u)) (pi : Function.Injective P) (qi : Function.Injective Q)
    (same : ∀ z w, (∑ t, a t * amp (P t) z w) = 0 ↔ (∑ u, b u * amp (Q u) z w) = 0)
    (z : I → Bool) : Shared P a z ↔ Shared Q b z := by
  constructor
  · intro shared u v hu hv
    have back := active h right qi left (fun x y => (same x y).symm)
    obtain ⟨i,hi,ei⟩ := back u hu
    obtain ⟨j,hj,ej⟩ := back v hv
    rw [← ei,← ej]
    exact shared i j hi hj
  intro shared i j hi hj
  obtain ⟨u,hu,eu⟩ := active h left pi right same i hi
  obtain ⟨v,hv,ev⟩ := active h left pi right same j hj
  rw [← eu,← ev]
  exact shared u v hu hv

assert_kernel_only active
assert_kernel_only shared_unique
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Isolate
