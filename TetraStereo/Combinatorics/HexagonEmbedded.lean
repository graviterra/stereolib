import TetraStereo.Combinatorics.HexagonRealizeEdges
import TetraStereo.Combinatorics.HexagonProjection

/-!
# Unbounded joint tests on embedded strips

The sites are indexed by rung and rail or middle position. All atoms must
be distinct and the only allowed bond intersections are shared endpoints.
This is an unconditional result, for every natural k, in Euclidean 3-space.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

def Realizable (L : ℕ) (v : ℕ → Bool) : Prop :=
  ∃ A X B, Ideal L A X B ∧ Embedded L A X B ∧ Matches L A X v

theorem embedding_of_spacing {L : ℕ} {v : ℕ → Bool} (h : WithSpacing L v) :
    Realizable L v := by
  obtain ⟨A,X,B,h,hs,hw⟩ := h
  exact ⟨A,X,B,h,h.embedding hs,hw⟩

/-- The full intersection of constraints is empty, although the prescribed
values belong to every projection of the *actual* realizations onto ≤ k sites. -/
theorem unbounded_embedded (k : ℕ) :
    Passes (lengthFor k) k (Realizable (lengthFor k)) (prescription k) ∧
      ¬ Realizable (lengthFor k) (prescription k) := by
  apply unbounded_projection k _ (fun _ h => embedding_of_spacing h)
  rintro v ⟨A,X,B,h,he,hw⟩
  exact ⟨A,X,B,h,fun _ _ hij hj => he.rail_ne (le_trans hij.le hj) hj hij.ne,hw⟩

/-- Any family of tests on the observed bits alone which accepts exactly the
realizable words must include a test depending on more than k recorded sites.
There is no bound on the number of tests or their allowed Boolean predicates. -/
theorem some_test_is_large {ι : Type*} (k : ℕ) (support : ι → Finset ℕ)
    (test : ι → (ℕ → Bool) → Prop)
    (inside : ∀ j, support j ⊆ Finset.range (lengthFor k - 1))
    (locality : ∀ j v w, (∀ i ∈ support j, v i = w i) → test j v → test j w)
    (exactness : ∀ w, Realizable (lengthFor k) w ↔ ∀ j, test j w) :
    ∃ j, k < (support j).card := by
  obtain ⟨passes,impossible⟩ := unbounded_embedded k
  by_contra! small
  apply impossible
  apply (exactness _).mpr
  intro j
  obtain ⟨v,hv,agree⟩ := passes _ (inside j) (small j)
  exact locality j _ _ agree ((exactness _).mp hv j)

assert_kernel_only unbounded_embedded
assert_kernel_only some_test_is_large

end TetraStereo.Combinatorics.HexagonStrip
