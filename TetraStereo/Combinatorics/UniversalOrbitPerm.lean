import TetraStereo.KernelOnly
import Mathlib.Logic.Equiv.Basic

/-!
# Exact atom exchanges for marked graphs

The ordered pair table can encode a directed bond type, including a
distinguished value for absence. Vertex colors can encode isotope and
other distinctions. Neither the table nor the colors need be injective.
The input list need only cover the sites. Repetitions may produce
duplicate permutations and do not affect membership.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit

structure Marking (I : Type) where
  kind : I → ℕ
  bond : I → I → ℕ

variable {I : Type} {m : Marking I} {π σ : Equiv.Perm I}

def Allowed (m : Marking I) (π : Equiv.Perm I) : Prop :=
  (∀ i, m.kind (π i) = m.kind i) ∧
    (∀ i j, m.bond (π i) (π j) = m.bond i j)

theorem Allowed.refl (m : Marking I) : Allowed m (Equiv.refl I) :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem Allowed.symm (h : Allowed m π) : Allowed m π.symm := by
  constructor
  · intro i
    simpa only [Equiv.apply_symm_apply] using (h.1 (π.symm i)).symm
  intro i j
  simpa only [Equiv.apply_symm_apply] using (h.2 (π.symm i) (π.symm j)).symm

theorem Allowed.trans (h : Allowed m π) (k : Allowed m σ) : Allowed m (π.trans σ) :=
  ⟨fun i => (k.1 _).trans (h.1 i),fun i j => (k.2 _ _).trans (h.2 i j)⟩

def preserves (atoms : List I) (m : Marking I) (π : Equiv.Perm I) : Bool :=
  atoms.all fun i => m.kind (π i) == m.kind i &&
    atoms.all fun j => m.bond (π i) (π j) == m.bond i j

theorem preserves_iff {atoms : List I} (full : ∀ i, i ∈ atoms)
    (m : Marking I) (π : Equiv.Perm I) :
    preserves atoms m π = true ↔ Allowed m π := by
  simp only [preserves,List.all_eq_true,Bool.and_eq_true,beq_iff_eq]
  exact ⟨fun h => ⟨fun i => (h i (full i)).1,fun i j => (h i (full i)).2 j (full j)⟩,
    fun h i _ => ⟨h.1 i,fun j _ => h.2 i j⟩⟩

variable [DecidableEq I]

def allPerms : List I → List (Equiv.Perm I)
  | [] => [Equiv.refl I]
  | x::xs =>
    let tail := allPerms xs
    (x::xs).flatMap fun y => tail.map fun τ => τ.trans (Equiv.swap x y)

theorem mem_allPerms (atoms : List I) (π : Equiv.Perm I)
    (fixed : ∀ i, i ∉ atoms → π i = i) : π ∈ allPerms atoms := by
  induction atoms generalizing π with
  | nil =>
    exact List.mem_singleton.mpr (Equiv.ext fun i => fixed i (by simp))
  | cons x xs ih =>
    have hy : π x ∈ x::xs := by
      by_contra h
      have e := π.injective (fixed (π x) h)
      exact h (by rw [e]; simp)
    let τ := π.trans (Equiv.swap x (π x))
    have ht : τ ∈ allPerms xs := by
      apply ih
      intro i hi
      by_cases e : i = x
      · subst i
        exact Equiv.swap_apply_right ..
      have he : i ∉ x::xs := by simp [hi,e]
      have ne : i ≠ π x := fun w => he (w.symm ▸ hy)
      change Equiv.swap x (π x) (π i) = i
      rw [fixed i he,Equiv.swap_apply_of_ne_of_ne e ne]
    rw [allPerms]
    refine List.mem_flatMap.mpr ⟨π x,hy,List.mem_map.mpr ⟨τ,ht,?_⟩⟩
    exact Equiv.ext fun i => Equiv.swap_apply_self x (π x) (π i)

def perms (atoms : List I) (m : Marking I) : List (Equiv.Perm I) :=
  (allPerms atoms).filter (preserves atoms m)

theorem mem_perms {atoms : List I} (full : ∀ i, i ∈ atoms) (m : Marking I)
    (π : Equiv.Perm I) : π ∈ perms atoms m ↔ Allowed m π := by
  rw [perms,List.mem_filter,preserves_iff full]
  exact and_iff_right (mem_allPerms atoms π (fun i h => (h (full i)).elim))

assert_kernel_only Allowed.refl
assert_kernel_only Allowed.symm
assert_kernel_only Allowed.trans
assert_kernel_only preserves_iff
assert_kernel_only mem_allPerms
assert_kernel_only mem_perms

/-- A directed three-cycle has three rotations. One unique site leaves only the identity. -/
private def triangle (kind : ℕ → ℕ) : Marking ℕ :=
  ⟨kind,fun i j => if j = (i+1)%3 then 1 else 0⟩

#guard (perms [0,1,2] (triangle fun _ => 0)).length == 3
#guard (perms [0,1,2] (triangle fun i => i%2)).length == 1

end TetraStereo.Combinatorics.Universal.Choice.Orbit
