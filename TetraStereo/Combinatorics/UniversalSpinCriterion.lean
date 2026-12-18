import TetraStereo.Combinatorics.UniversalSpinFilter
import TetraStereo.Combinatorics.UniversalSpinWords

/-!
# Detecting a concealed symmetry change at a return in total spin

A site symmetry acts on the full Hilbert space. The total spin label is an
eigenvalue of a fixed self-adjoint observable (usually S²). An exclusive
return means that every ground vector carries the specified label at both
ends and no nonzero ground vector carries it at the intervening sample.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn
open Module Module.End LinearMap

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [Group G]
variable (H : Module.End ℂ V) (E : ℂ) (U : G →* Module.End ℂ V)
  (hu : ∀ g, Commute H (U g))

/-- The actual action on an eigenspace, without choosing a basis there. -/
def levelAction : G →* Module.End ℂ (eigenspace H E) where
  toFun g := (U g).restrict (preserves H E (U g) (hu g))
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp

variable (K : Module.End ℂ V) (F : ℂ) (ku : ∀ g, Commute K (U g))

/-- A single invertible identification must work simultaneously for every
group element. In particular multiplicities matter. -/
def SameSymmetry : Prop :=
  ∃ e : (eigenspace H E) ≃ₗ[ℂ] (eigenspace K F),
    ∀ g v, e (levelAction H E U hu g v) = levelAction K F U ku g (e v)

/-- The test at two arbitrary levels, including reducible and repeated copies. -/
theorem level_iff [Fintype G] (h : H.IsSymmetric) (k : K.IsSymmetric) :
    SameSymmetry H E U hu K F ku ↔
      ∀ g, reading H E (U g) = reading K F (U g) := by
  rw [SameSymmetry, ← SpinCharacter.character_iff_equiv]
  exact forall_congr' fun g => by
    rw [reading_restrict H E h _ (hu g), reading_restrict K F k _ (ku g)]
    rfl

/-- A real lowest eigenvalue, with every eigenvalue included in the comparison. -/
def Bottom (A : Module.End ℂ V) (e : ℂ) : Prop :=
  e.im = 0 ∧ A.HasEigenvalue e ∧ ∀ r : ℂ, A.HasEigenvalue r → e.re ≤ r.re

/-- Actual subspaces, allowing arbitrarily many ground vectors. -/
def Returns (C A B D : Module.End ℂ V) (s a b d : ℂ) : Prop :=
  eigenspace A a ≤ eigenspace C s ∧
  Disjoint (eigenspace B b) (eigenspace C s) ∧
  eigenspace D d ≤ eigenspace C s

theorem pure_iff (h : H.IsSymmetric) :
    eigenspace H E ≤ eigenspace K F ↔ K * projector H E = F • projector H E := by
  constructor
  · intro l
    exact LinearMap.ext fun x => mem_eigenspace_iff.mp (l (projector_into H E h x))
  · intro eq x hx
    have hi : K (projector H E x) = F • projector H E x := LinearMap.congr_fun eq x
    rw [projector_on H E hx] at hi
    exact mem_eigenspace_iff.mpr hi

theorem absent_iff (h : H.IsSymmetric) (k : K.IsSymmetric) (c : Commute H K) :
    Disjoint (eigenspace H E) (eigenspace K F) ↔ projector K F * projector H E = 0 := by
  rw [Submodule.disjoint_def]
  constructor
  · intro no
    refine LinearMap.ext fun x => no _ ?_ (projector_into K F k _)
    exact preserves H E _ (commutes K F H c.symm).symm _ (projector_into H E h x)
  · intro eq x hx hy
    have hi : projector K F (projector H E x) = 0 := LinearMap.congr_fun eq x
    rwa [projector_on H E hx, projector_on K F hy] at hi

/-- All data are finite. C is typically total spin squared, U the fixed site
action. No basis of the ground space is supplied. -/
structure Snapshot (C : Module.End ℂ V) (U : G →* Module.End ℂ V) where
  op : Module.End ℂ V
  energy : ℂ
  hermitian : op.IsSymmetric
  lowest : Bottom op energy
  spin : Commute op C
  invariant : ∀ g, Commute op (U g)

variable {C : Module.End ℂ V} {R : G →* Module.End ℂ V}
variable (a b d : Snapshot C R) (s : ℂ)

/-- A return with different symmetry representations at its ends. -/
def Concealed : Prop :=
  Returns C a.op b.op d.op s a.energy b.energy d.energy ∧
  ¬ SameSymmetry a.op a.energy R a.invariant d.op d.energy d.invariant

/-- Finite input criterion. A single symmetry element with different
filtered traces detects a change. The middle sample may have several spins
as long as the returning spin is absent. -/
theorem concealed_iff [Fintype G] (hc : C.IsSymmetric) :
    Concealed a b d s ↔
      C * projector a.op a.energy = s • projector a.op a.energy ∧
      projector C s * projector b.op b.energy = 0 ∧
      C * projector d.op d.energy = s • projector d.op d.energy ∧
      ∃ g, reading a.op a.energy (R g) ≠ reading d.op d.energy (R g) := by
  classical
  rw [Concealed, Returns, pure_iff _ _ _ _ a.hermitian, pure_iff _ _ _ _ d.hermitian,
    absent_iff _ _ _ _ b.hermitian hc b.spin,
    level_iff _ _ _ _ _ _ _ a.hermitian d.hermitian, not_forall, and_assoc, and_assoc]

theorem word_iff [Fintype G] {L : Type} (letters : L → G)
    (gen : SpinCharacter.Generates letters) :
    SameSymmetry a.op a.energy R a.invariant d.op d.energy d.invariant ↔
      ∀ w : List L, w.length < (finrank ℂ (eigenspace a.op a.energy))^2 +
        (finrank ℂ (eigenspace d.op d.energy))^2 →
        reading a.op a.energy (R (w.map letters).prod) =
          reading d.op d.energy (R (w.map letters).prod) := by
  rw [SameSymmetry, ← SpinCharacter.words_iff_equiv _ _ letters gen]
  refine forall_congr' fun w => forall_congr' fun _ => ?_
  rw [reading_restrict _ _ a.hermitian _ (a.invariant _),
    reading_restrict _ _ d.hermitian _ (d.invariant _)]
  rfl

assert_kernel_only concealed_iff
assert_kernel_only word_iff
assert_kernel_only level_iff

end TetraStereo.Combinatorics.SpinReturn
