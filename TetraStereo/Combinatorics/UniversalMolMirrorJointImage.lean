import TetraStereo.Combinatorics.UniversalMolMirrorJointProfile
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic

/-!
# Reduce two actions of an arbitrary group to their common finite image

Record both permutations of each group element together. Every test
list on this image lifts to a list of the same length, preserving all
outcomes for both actions. A single conjugacy on the image therefore
works for every original group element.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
variable {I G : Type} [Fintype I] [DecidableEq I] [Group G]

theorem transfer (k : ℕ)
    (solve : ∀ {H : Type} [Group H] [Fintype H] (r s : H →* Equiv.Perm I),
      (∀ ws : List H, ws.length ≤ k →
        hits Finset.univ (fixes r) ws = hits Finset.univ (fixes s) ws) →
      ∃ u : Equiv.Perm I, ∀ g i, u (r g i) = s g (u i))
    (p q : G →* Equiv.Perm I)
    (h : ∀ ws : List G, ws.length ≤ k →
      hits Finset.univ (fixes p) ws = hits Finset.univ (fixes q) ws) :
    ∃ u : Equiv.Perm I, ∀ g i, u (p g i) = q g (u i) := by
  classical
  let f := p.prod q
  letI : Fintype f.range := Fintype.ofFinite _
  let r : f.range →* Equiv.Perm I := (MonoidHom.fst _ _).comp f.range.subtype
  let s : f.range →* Equiv.Perm I := (MonoidHom.snd _ _).comp f.range.subtype
  have same (ws : List f.range) (size : ws.length ≤ k) :
      hits Finset.univ (fixes r) ws = hits Finset.univ (fixes s) ws := by
    obtain ⟨xs,rfl⟩ := List.map_surjective_iff.mpr f.rangeRestrict_surjective ws
    rw [List.length_map] at size
    simp only [hits, List.all_map]
    exact h xs size
  obtain ⟨u,hu⟩ := solve r s same
  exact ⟨u,fun g => hu (f.rangeRestrict g)⟩

assert_kernel_only transfer
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
