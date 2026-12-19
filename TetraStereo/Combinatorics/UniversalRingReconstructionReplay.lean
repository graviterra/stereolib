import TetraStereo.Combinatorics.UniversalRingReconstructionDecoder
import TetraStereo.Combinatorics.UniversalRingReconstructionObstructionRadial
import Mathlib.Data.Finset.Prod

/-!
# The query budget and two explicit four-site equality matrices

The integer names of the responses are arbitrary. On the tetrahedron
these matrices encode the exact coincidences at every nonzero radial
amplitude. The same permutation search handles both matrices.
-/
namespace TetraStereo.Combinatorics.RingBoundary

theorem Recover.budget (J : Type) [Fintype J] [DecidableEq J] :
    (Finset.univ : Finset J).offDiag.card = Fintype.card J * (Fintype.card J - 1) := by
  rw [Finset.offDiag_card,Finset.card_univ,Nat.mul_sub,Nat.mul_one]

namespace Obstruction
open Universal.Choice.Orbit Equiv

def responses (cyclic : Bool) (i j : I) : I := step cyclic (back cyclic i) j

private theorem code_eq : ∀ b i j k l, responses b i j = responses b k l ↔
    ∃ a, step b a i = k ∧ step b a j = l := by decide

theorem responses_iff {Y : Type} {b : Bool} {read : Table I → Y}
    (h : Faithful (mark b) read) {t : ℝ} (ht : t ≠ 0) (i j k l : I) :
    responses b i j = responses b k l ↔ read (double i j t) = read (double k l t) := by
  rw [double_iff h ht,code_eq]
  constructor
  · rintro ⟨a,h1,h2⟩
    exact ⟨_,allowed_shift b a,h1,h2⟩
  rintro ⟨g,ag,x,y⟩
  rw [normal ag] at x y
  exact ⟨g 0,x,y⟩

def fourSites : List I := [0,1,2,3]

theorem replay (b : Bool) (g : Perm I) :
    g ∈ Recover.scan fourSites (responses b) ↔ g ∈ Recover.stabilizer (mark b) (table tetra) := by
  rw [Recover.scan_iff fourSites (by decide),center_group]
  constructor
  · intro pass
    have e (i j) : responses b (g i) (g j) = responses b i j := by
      by_cases ne : i = j
      · subst j
        exact (code_eq _ _ _ _ _).mpr (by
          obtain ⟨k,a,h⟩ := transitive b (g i) i
          rw [normal a] at h
          exact ⟨k 0,h,h⟩)
      exact pass i j ne
    refine ⟨fun _ => rfl,?_⟩
    intro i j
    obtain ⟨k,a,d⟩ := (code_eq _ _ _ _ _).mp (e i j).symm
    rw [← a,← d]
    exact (allowed_shift b k).2 i j
  intro ag i j _
  have eq := normal (b := b) (g := g) ag
  rw [eq]
  exact ((code_eq b i j _ _).mpr ⟨g 0,rfl,rfl⟩).symm

theorem matrix_cyclic : responses true =
    ![![0,1,2,3], ![3,0,1,2], ![2,3,0,1], ![1,2,3,0]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem matrix_klein : responses false =
    ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

#guard (Recover.scan fourSites (responses true)).length == 4
#guard (Recover.scan fourSites (responses false)).length == 4

assert_kernel_only responses_iff
assert_kernel_only replay
assert_kernel_only matrix_cyclic
assert_kernel_only matrix_klein
assert_kernel_only Recover.budget

end Obstruction
end TetraStereo.Combinatorics.RingBoundary
