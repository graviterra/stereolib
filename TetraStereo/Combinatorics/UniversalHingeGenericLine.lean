import TetraStereo.Combinatorics.UniversalHingeGenericCurve
import Mathlib.Algebra.Polynomial.Roots

/-! # One line of perturbations

Each required nonvanishing is polynomial on the line joining the input
to the moment-curve witness. Its value at parameter one certifies that
only finitely many parameters can violate it, even when several sites
are initially coincident. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type} [Fintype I]
open Polynomial

def nudge (p : I → V) (t : ℝ) (i : I) : V :=
  p i + t • (moment (rankLabel i)-p i)

@[simp] theorem nudge_zero (p : I → V) : nudge p 0 = p := by
  ext i
  simp [nudge]

@[simp] theorem nudge_one (p : I → V) (i : I) : nudge p 1 i = moment (rankLabel i) := by
  simp [nudge]

theorem nudge_continuous (p : I → V) : Continuous (nudge p) := by
  unfold nudge
  fun_prop

def chordPoly (p : I → V) (i j : I) (k : Fin 3) : Polynomial ℝ :=
  C ((p j - p i) k) +
  X * C ((moment (rankLabel j)-moment (rankLabel i)) k - (p j - p i) k)

theorem chordPoly_eval (p : I → V) (i j : I) (k : Fin 3) (t : ℝ) :
    (chordPoly p i j k).eval t = (nudge p t j - nudge p t i) k := by
  simp [chordPoly,nudge]
  ring

theorem nonzero_cofinite (f : ℝ → ℝ) (P : Polynomial ℝ)
    (h : ∀ t, P.eval t = f t) (witness : f 1 ≠ 0) :
    ∀ᶠ t in cofinite, f t ≠ 0 := by
  classical
  have nz : P ≠ 0 := by
    intro e
    exact witness (by rw [← h,e,eval_zero])
  filter_upwards [P.roots.toFinset.eventually_cofinite_notMem] with t ht
  intro he
  exact ht (Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (by rw [IsRoot,h,he])))

theorem nudge_pair (p : I → V) {i j : I} (ij : i ≠ j) :
    ∀ᶠ t in cofinite, nudge p t i ≠ nudge p t j := by
  have witness : (nudge p 1 j - nudge p 1 i) 0 ≠ 0 := by
    rw [nudge_one,nudge_one]
    exact moment_pair (rankLabel_ne ij)
  filter_upwards [nonzero_cofinite _ _ (chordPoly_eval p i j 0) witness] with t ht
  intro e
  exact ht (by simp [e])

theorem nudge_bent (p : I → V) {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∀ᶠ t in cofinite, Bent (nudge p t i) (nudge p t j) (nudge p t k) := by
  let u := chordPoly p i j
  let v := chordPoly p i k
  let f (t : ℝ) := (cp (nudge p t j - nudge p t i) (nudge p t k - nudge p t i)) 2
  have ok : ∀ᶠ t in cofinite, f t ≠ 0 := by
    apply nonzero_cofinite _ (u 0 * v 1 - u 1 * v 0)
    · intro t
      simp [u,v,f,cp,chordPoly_eval]
    simp only [f,nudge_one]
    exact moment_triple (rankLabel_ne ij) (rankLabel_ne ik) (rankLabel_ne jk)
  filter_upwards [ok] with t ht
  intro e
  exact ht (by simp [f,e])

assert_kernel_only nudge_zero
assert_kernel_only nudge_one
assert_kernel_only nudge_continuous
assert_kernel_only chordPoly_eval
assert_kernel_only nonzero_cofinite
assert_kernel_only nudge_pair
assert_kernel_only nudge_bent
end
end TetraStereo.Combinatorics.Universal.Hinge
