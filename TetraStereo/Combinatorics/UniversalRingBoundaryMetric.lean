import TetraStereo.Combinatorics.UniversalRingBoundaryStrata
import TetraStereo.Combinatorics.UniversalOrbitPerm
import TetraStereo.Combinatorics.UniversalPathMotion
import Mathlib.Data.Fintype.Perm

/-!
# Symmetry emergence for arbitrary marked distance families

S may be any set of squared-distance tables. In particular it can be
the image of an exact constrained realization problem. Its subspace
topology excludes all perturbations outside the feasible set.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit Equiv HexagonStrip
noncomputable section

abbrev Table (I : Type) := I × I → ℝ

variable {I : Type}

def table (p : I → V) : Table I := fun ij => ‖p ij.1 - p ij.2‖^2

theorem continuous_table : Continuous (table (I := I)) := by
  unfold table
  fun_prop

def Preserved (D : Table I) (g : Perm I) := ∀ i j, D (g i,g j) = D (i,j)

theorem preserved_iff (p : I → V) (g : Perm I) :
    Preserved (table p) g ↔ ∃ R : UniversalStereo.Path.Motion, ∀ i, R (p i) = p (g i) := by
  refine Iff.trans ?_ (UniversalStereo.Path.motion_iff (p := p) (q := p ∘ g))
  exact forall_congr' fun _ => forall_congr' fun _ => eq_comm

def Symmetric (m : Marking I) (D : Table I) :=
  ∃ g : Perm I, Allowed m g ∧ g ≠ 1 ∧ Preserved D g

theorem symmetric_iff (m : Marking I) (p : I → V) :
    Symmetric m (table p) ↔ ∃ g : Perm I, Allowed m g ∧ g ≠ 1 ∧
      ∃ R : UniversalStereo.Path.Motion, ∀ i, R (p i) = p (g i) := by
  simp only [Symmetric,preserved_iff]

variable [Fintype I] [DecidableEq I] (m : Marking I) (S : Set (Table I))

open scoped Classical in
def fixes (D : S) : Finset (Perm I) :=
  Finset.univ.filter fun g => Allowed m g ∧ Preserved D.val g

theorem mem_fixes (D : S) (g : Perm I) :
    g ∈ fixes m S D ↔ Allowed m g ∧ Preserved D.val g := by
  classical
  simp [fixes]

theorem closed_fixes (g : Perm I) : IsClosed {D : S | g ∈ fixes m S D} := by
  simp only [mem_fixes, Preserved, Set.setOf_and, Set.setOf_forall]
  exact isClosed_const.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply _).comp continuous_subtype_val)
      ((continuous_apply _).comp continuous_subtype_val))

/-- Nearby admissible reports can lose one of these permutations.
The same graph permutation must fail along arbitrarily small
perturbations. A different witness at each scale is unnecessary. -/
def Emerges (D : S) : Prop :=
  ∃ g : Perm I, Allowed m g ∧ Preserved D.val g ∧
    D ∈ closure {E : S | ¬ Preserved E.val g}

theorem emerges_gain (D : S) : Emerges m S D ↔ Gain (fixes m S) D := by
  simp only [Emerges, Gain, mem_fixes]
  apply exists_congr
  intro g
  by_cases h : Allowed m g <;> simp [h]

theorem boundary_iff (D : S) :
    D ∈ frontier (below (fixes m S) (fixes m S D).card) ↔ Emerges m S D := by
  rw [emerges_gain,gain_iff _ (closed_fixes m S)]

theorem measured_boundary_iff {Y : Type} [TopologicalSpace Y] (read : S → Y)
    (ct : Continuous read) (op : IsOpenMap read)
    (counts : ∀ x y, read x = read y → (fixes m S x).card = (fixes m S y).card) (D : S) :
    read D ∈ frontier (read '' below (fixes m S) (fixes m S D).card) ↔ Emerges m S D := by
  rw [emerges_gain, measured_iff _ (closed_fixes m S) read ct op counts]

omit [Fintype I] [DecidableEq I] in
theorem emerges_symmetric (D : S) (h : Emerges m S D) : Symmetric m D.val := by
  obtain ⟨g,hg,e,cl⟩ := h
  refine ⟨g,hg,?_,e⟩
  rintro rfl
  obtain ⟨E,ne⟩ := (mem_closure_iff_frequently.mp cl).exists
  exact ne fun _ _ => rfl

assert_kernel_only continuous_table
assert_kernel_only preserved_iff
assert_kernel_only symmetric_iff
assert_kernel_only closed_fixes
assert_kernel_only boundary_iff
assert_kernel_only measured_boundary_iff
assert_kernel_only emerges_symmetric

end
end TetraStereo.Combinatorics.RingBoundary
