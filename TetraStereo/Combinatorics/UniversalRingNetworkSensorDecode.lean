import TetraStereo.Combinatorics.UniversalRingNetworkSensorCover

/-!
# A component cover exactly prices the anchored common test

One slot means one addressed placement. The centre is a known anchor.
The copies are queries about the chosen tables. We count neither
arbitrary relabelled inputs as extra deformations nor bits as slots.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
open Universal.Choice.Orbit

variable {I J : Type} {bond : I → I → Prop} {p : I → V}

def needed (bond : I → I → Prop) (p : I → V) :=
  (candidates bond p : Set (Perm I)) \ {1}

def decodes (bond : I → I → Prop) (p : I → V) (q : J → I → V) :=
  ∀ m, Marks bond m →
    solve (candidates bond p) (table p) (Set.range (table ∘ q)) (common m) =
      (stabilizer m (table p) : Set (Perm I))

theorem decode_iff (q : J → I → V) :
    decodes bond p q ↔ breaks (needed bond p) q := by
  classical
  let S := Set.range (table ∘ q)
  have pan : Panel S S := ⟨Subset.rfl,fun E e => ⟨E,e,Subset.rfl⟩⟩
  constructor
  · intro h g e
    by_contra! bad
    obtain ⟨i,move⟩ : ∃ i, g i ≠ i := by
      by_contra! all
      exact e.2 (Equiv.ext all)
    let m : Marking I := ⟨fun j => if j = i then 1 else 0,
      fun j k => if bond j k then 1 else 0⟩
    have u : Marks bond m := by
      intro j k
      by_cases r : bond j k <;> simp [m,r]
    have b : g ∈ blind (candidates bond p) S := by
      refine ⟨e.1,?_⟩
      rintro _ ⟨j,rfl⟩
      exact bad j
    have a : g ∈ solve (candidates bond p) (table p) S (common m) :=
      (solve_iff pan u).mpr ⟨1,Subgroup.one_mem _,by simpa using b⟩
    have z : g ∈ stabilizer m (table p) := by
      change g ∈ (stabilizer m (table p) : Set (Perm I))
      rw [← h m u]
      exact a
    have c := z.1.1 i
    simp [m,move] at c
  intro h m u
  apply solve_exact pan u
  intro g a
  by_cases eq : g = 1
  · rw [eq]
    exact Subgroup.one_mem _
  obtain ⟨j,ne⟩ := h g ⟨a.1,eq⟩
  exact (ne (a.2 _ ⟨j,rfl⟩)).elim

theorem budget_iff [Finite I] [Finite J] (bond : I → I → Prop) (p : I → V)
    (A : (I → V) → Prop) (W : J → (I → V) → Prop) :
    (∀ U ∈ 𝓝 p, ∃ q : J → I → V, (∀ j, q j ∈ U ∧ legal bond p A (q j) ∧ W j (q j)) ∧
      decodes bond p q) ↔ cover bond p A W (needed bond p) := by
  simp only [decode_iff]
  exact samples_iff _ _

assert_kernel_only decode_iff
assert_kernel_only budget_iff
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor
