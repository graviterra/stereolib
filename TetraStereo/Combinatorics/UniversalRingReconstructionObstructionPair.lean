import TetraStereo.Combinatorics.UniversalRingReconstructionObstructionGeometry
import TetraStereo.Combinatorics.UniversalRingReconstructionCell

/-!
# Recovering the action through joint comparisons of site probes

An oracle tests two ordered probes against two others under one common
relabeling. The decoder sees only this relation and the probe list. For
a site-indexed family separating sites and transported by relabeling,
matching every pair recovers the whole marked stabilizer. Each pair may
have a different witness. This works because every constraint on an
allowed permutation has arity at most two.

For the tetrahedral family the probes can be taken in any neighborhood
of the center. The single-probe orbits coincide but a single comparison
of ordered pairs already distinguishes the two examples.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Obstruction
open Universal.Choice.Orbit Equiv Set Filter Topology
noncomputable section

section General
variable {J : Type}

/-- The paired measurement predicate. Inverse indexing transports a
distinguished site forward. -/
def joint (m : Marking J) (D X Y X' Y' : Table J) : Prop :=
  ∃ g ∈ Recover.stabilizer m D, relabel g.symm X = X' ∧ relabel g.symm Y = Y'

def decode (q : J → Table J) (test : Table J → Table J → Table J → Table J → Prop) :
    Set (Perm J) := {g | ∀ i j, test (q i) (q j) (q (g i)) (q (g j))}

theorem pair_recovery (m : Marking J) (D : Table J) (q : J → Table J)
    (inj : Function.Injective q)
    (move : ∀ g ∈ Recover.stabilizer m D, ∀ i, relabel g.symm (q i) = q (g i)) :
    decode q (joint m D) = (Recover.stabilizer m D : Set (Perm J)) := by
  ext g
  constructor
  · intro ok
    have pair (i j : J) : ∃ h ∈ Recover.stabilizer m D, h i = g i ∧ h j = g j := by
      obtain ⟨h, a, u, v⟩ := ok i j
      exact ⟨h, a, inj ((move h a i).symm.trans u), inj ((move h a j).symm.trans v)⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      obtain ⟨h, a, u, _⟩ := pair i i
      rw [← u]
      exact a.1.1 i
    · intro i j
      obtain ⟨h, a, u, v⟩ := pair i j
      rw [← u, ← v]
      exact a.1.2 i j
    · intro i j
      obtain ⟨h, a, u, v⟩ := pair i j
      rw [← u, ← v]
      exact a.2 i j
  · exact fun a i j => ⟨g, a, move g a i, move g a j⟩

end General

theorem center_group (b : Bool) : Recover.stabilizer (mark b) (table tetra) = group b := by
  apply SetLike.ext
  intro g
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro i j
  simp only [tetra_dist, g.injective.eq_iff]

theorem center_no_iso :
    IsEmpty (Recover.stabilizer (mark true) (table tetra) ≃*
      Recover.stabilizer (mark false) (table tetra)) := by
  rw [center_group, center_group]
  exact no_iso

theorem paired_rays (b : Bool) {t : ℝ} (h : t ≠ 0) :
    decode (fun i => ray i t) (joint (mark b) (table tetra)) = (group b : Set (Perm I)) := by
  rw [pair_recovery (mark b) (table tetra) _ (separate h) (fun g _ i => transport i t g.symm),
    center_group]

theorem distinguishes {t : ℝ} (h : t ≠ 0) :
    joint (mark true) (table tetra) (ray 0 t) (ray 1 t) (ray 1 t) (ray 2 t) ∧
    ¬ joint (mark false) (table tetra) (ray 0 t) (ray 1 t) (ray 1 t) (ray 2 t) := by
  constructor
  · refine ⟨shift true 1, ?_, transport 0 t _, transport 1 t _⟩
    rw [center_group]
    exact allowed_shift _ _
  · rintro ⟨g, hg, x, y⟩
    rw [transport] at x y
    have e := hg.1.2 0 1
    have x' : g 0 = 1 := separate h x
    have y' : g 1 = 2 := separate h y
    rw [x', y'] at e
    exact (by decide : (mark false).bond 1 2 ≠ (mark false).bond 0 1) e

theorem nearby (U : Set (Table I)) (u : U ∈ 𝓝 (table tetra)) :
    ∃ t : ℝ, t ≠ 0 ∧ (∀ i, ray i t ∈ U ∩ family) ∧
      ∀ b, decode (fun i => ray i t) (joint (mark b) (table tetra)) =
        (group b : Set (Perm I)) := by
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ray i t ∈ U := by
    rw [eventually_all]
    intro i
    exact (along i).continuousAt (by rw [ray_zero]; exact u)
  obtain ⟨t, ht, pos⟩ := ((near.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    eventually_mem_nhdsWithin).exists
  exact ⟨t, ne_of_gt pos, fun i => ⟨ht i, i, t, rfl⟩, fun b => paired_rays b (ne_of_gt pos)⟩

assert_kernel_only pair_recovery
assert_kernel_only center_group
assert_kernel_only center_no_iso
assert_kernel_only paired_rays
assert_kernel_only distinguishes
assert_kernel_only nearby

end
end TetraStereo.Combinatorics.RingBoundary.Obstruction
