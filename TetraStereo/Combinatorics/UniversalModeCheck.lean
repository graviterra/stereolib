import TetraStereo.Combinatorics.UniversalModeReduction
import TetraStereo.Combinatorics.UniversalModeGramMeter
import TetraStereo.Combinatorics.UniversalModeSegment
import Mathlib.Algebra.Group.Fin.Basic

/-! # The rational profile test with arbitrary pairs of segments

The input lists mean squared chords, indexed by cyclic separation.
No claim is made about individual chord lengths. The witness is spatial
and must separate every pair of segments on the input list, which may
include bonds, diagonals and repeated endpoints.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip HexagonCage.Runtime Universal.Flip.Fan UniversalStereo
open scoped InnerProductSpace
variable {n : ℕ} [NeZero n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cyclic (d : Fin n → ℚ) : QGram n := fun i j => d (j-i)
def anchored (d : Fin n → ℚ) : QGram n := fun i j => (d i + d j - d (j-i)) / 2
def Pos (d : Fin n → ℚ) := ∀ i, i ≠ 0 → 0 < d i
def Spatial (d : Fin n → ℚ) (pairs : List (Quad (Fin n))) :=
  ∃ y : Fin n → V, profile y = (fun j => (d j : ℝ)) ∧ Embedded pairs y

variable {d : Fin n → ℚ} {p : Fin n → E}

theorem psd_of_table (h : Table (fun j => (d j : ℝ)) p) :
    d 0 = 0 ∧ (psdM (anchored d)).out = true := by
  have e (i : Fin n) : ‖p i - p 0‖^2 = (d i : ℝ) := by
    rw [norm_sub_rev,h,sub_zero]
  have z := e 0
  simp at z
  refine ⟨by exact_mod_cast z.symm,psdM_of_inner _ (fun i => p i - p 0) ?_⟩
  intro i j
  have a := norm_sub_sq_real (p i-p 0) (p j-p 0)
  rw [sub_sub_sub_cancel_right,h,e,e] at a
  unfold anchored
  push_cast
  linarith

theorem table_of_psd (z : d 0 = 0) (v : (psdM (anchored d)).out = true) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin n), Table (fun j => (d j : ℝ)) x := by
  obtain ⟨x,hx⟩ := (psdM_iff _).mp v
  refine ⟨x,fun i j => ?_⟩
  rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    hx,hx,hx]
  simp only [anchored,sub_self,z]
  push_cast
  ring

omit [InnerProductSpace ℝ E] in
theorem injective_iff (h : Table (fun j => (d j : ℝ)) p) :
    Function.Injective p ↔ Pos d := by
  constructor
  · intro inj i hi
    have e : 0 < ‖p 0 - p i‖^2 :=
      pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne hi.symm))) _
    rw [h,sub_zero] at e
    change 0 < (d i : ℝ) at e
    exact_mod_cast e
  intro pos i j eq
  by_contra ne
  have f := pos (j-i) (sub_ne_zero.mpr (Ne.symm ne))
  have a := h i j
  simp [eq] at a
  exact f.ne (by exact_mod_cast a)

def Legal (d : Fin n → ℚ) (pairs : List (Quad (Fin n))) :=
  ∀ q ∈ pairs, Atlas.separatedQ (cyclic d) q.1 q.2.1 q.2.2.1 q.2.2.2 = true

theorem embedded_iff (h : Table (fun j => (d j : ℝ)) p) (pairs : List (Quad (Fin n))) :
    Embedded pairs p ↔ Pos d ∧ Legal d pairs := by
  have tab : ∀ i j, ‖p i - p j‖^2 = (cyclic d i j : ℝ) := h
  simp only [Embedded,injective_iff h,Legal,separatedQ_iff tab,apart]

theorem spatial_iff (d : Fin n → ℚ) (pairs : List (Quad (Fin n))) :
    Spatial d pairs ↔ (d 0 = 0 ∧ (psdM (anchored d)).out = true) ∧ Pos d ∧ Legal d pairs := by
  unfold Spatial
  constructor
  · intro e
    obtain ⟨x,h,g⟩ := (profile_iff _ _).mp e
    exact ⟨psd_of_table h,(embedded_iff h _).mp g⟩
  rintro ⟨⟨z,v⟩,g⟩
  obtain ⟨x,h⟩ := table_of_psd z v
  exact table_sufficient h ((embedded_iff h _).mpr g)

assert_kernel_only psd_of_table
assert_kernel_only table_of_psd
assert_kernel_only injective_iff
assert_kernel_only embedded_iff
assert_kernel_only spatial_iff
end TetraStereo.Combinatorics.Universal.Mode
