import TetraStereo.Combinatorics.UniversalFlipFanPreserve

/-!
# The strict maximum rule for a fan of distinct sites

The endpoint test for the unrestricted fan becomes exact for injective
motions by changing a weak maximum into a unique maximum. If no sign
must reverse, cap the squared AB length at the larger endpoint value.
This removes every possible tied flattening while retaining a path.
If a sign must reverse, uniqueness already rules out tied flattening.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open Set HexagonStrip

variable {J : Type} {l L : ℝ} {k : J → ℝ} {p q : (Fin 3 ⊕ J) → V}

theorem unique_flat (m : Model l L k p) (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (hp : Function.Injective p) {j : J} (flat : orient (p ∘ cell j) = 0) :
    4-k j ∈ Icc l L ∧ ∀ i, i ≠ j → k i < k j := by
  obtain ⟨band,peak⟩ := m.maximal hl hk j flat
  obtain ⟨s,hs,h⟩ := m
  have pos := hl.trans_le hs.1
  refine ⟨band,fun i ne => (peak i).lt_of_ne fun eq => ?_⟩
  exact (Model.tied_strict h pos hk hp ne.symm eq.symm).ne
    (((h j).flat_iff pos (hk j)).mp flat)

theorem no_tie_unique (hl : 0 < l) (hk : ∀ i, 0 < k i)
    {r : J} (peak : ∀ i, i ≠ r → k i < k r) : NoTieFlat l L k := by
  intro z hz i j ne eq flat
  have bound := (hz.maximal hl hk i flat).2 r
  by_cases e : i = r
  · exact (peak j (ne.symm.trans_eq e)).not_ge (eq ▸ bound)
  exact (peak i e).not_ge bound

theorem injective_motion [Finite J] [Nonempty J] (hl : 0 < l) (hk : ∀ j, 0 < k j)
    (hp : Model l L k p) (hq : Model l L k q)
    (ip : Function.Injective p) (iq : Function.Injective q) :
    JoinedIn {z | Model l L k z ∧ Function.Injective z} p q ↔ ∀ j,
      orient (p ∘ cell j) * orient (q ∘ cell j) < 0 →
        4-k j ∈ Icc l L ∧ ∀ i, i ≠ j → k i < k j := by
  constructor
  · intro path j opp
    obtain ⟨z,⟨m,inj⟩,flat⟩ := Tree.must_zero path (cell j) opp
    exact unique_flat m hl hk inj flat
  intro pass
  by_cases flip : ∃ j, orient (p ∘ cell j) * orient (q ∘ cell j) < 0
  · obtain ⟨r,h⟩ := flip
    apply preserve hl hk ip (no_tie_unique hl hk (pass r h).2)
    apply (family_motion hl hk hp hq).mpr
    intro j opp
    obtain ⟨band,peak⟩ := pass j opp
    exact ⟨band,fun i => (eq_or_ne i j).elim (fun e => le_of_eq (congrArg k e))
      (fun ne => (peak i ne).le)⟩
  obtain ⟨s,hs,a⟩ := hp
  obtain ⟨t,ht,b⟩ := hq
  have x : Model l (max s t) k p := ⟨s,⟨hs.1,le_max_left _ _⟩,a⟩
  have y : Model l (max s t) k q := ⟨t,⟨ht.1,le_max_right _ _⟩,b⟩
  have safe : NoTieFlat l (max s t) k := by
    intro z m i j ne eq flat
    have bound := (m.maximal hl hk i flat).1.2
    exact (max_lt (Model.tied_strict a (hl.trans_le hs.1) hk ip ne eq)
      (Model.tied_strict b (hl.trans_le ht.1) hk iq ne eq)).not_ge bound
  have path := (family_motion hl hk x y).mpr fun j h => (flip ⟨j,h⟩).elim
  apply (preserve hl hk ip safe path).mono
  rintro z ⟨⟨u,hu,c⟩,inj⟩
  exact ⟨⟨u,⟨hu.1,hu.2.trans (max_le hs.2 ht.2)⟩,c⟩,inj⟩

assert_kernel_only unique_flat
assert_kernel_only no_tie_unique
assert_kernel_only injective_motion
end TetraStereo.Combinatorics.Universal.Flip.Fan
