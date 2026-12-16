import TetraStereo.Combinatorics.UniversalMolFluxDepthPeriod
import Mathlib.Algebra.Ring.Int.Parity

/-!
# An integer dependence forces an odd period

Divide any nonzero relation by two until at least one coefficient
is odd. The other step lengths transport that edge's increment, so
an odd number of successive increments in its own direction forms
one period.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

variable {K : Type} {d : K → ℝ} {k : K}

theorem odd_relation [Fintype K] (dep : ¬LinearIndependent ℤ d) :
    ∃ z : K → ℤ, ∑ i, z i • d i = 0 ∧ ∃ k, ¬Even (z k) := by
  classical
  obtain ⟨g,hg,j,hj⟩ := Fintype.not_linearIndependent_iff.mp dep
  by_contra! even
  let P (n : ℕ) := ∃ z : K → ℤ, ∑ i, z i • d i = 0 ∧ z j ≠ 0 ∧ (z j).natAbs = n
  have existsP : ∃ n, P n := ⟨_,g,hg,hj,rfl⟩
  obtain ⟨z,hz,ne,len⟩ := Nat.find_spec existsP
  have dbl (i : K) : ∃ x, z i = x + x := even z hz i
  choose y hy using dbl
  have h : ∑ i, y i • d i = 0 := by
    have r : ∑ i, (y i • d i + y i • d i) = 0 := by
      simpa only [← add_smul,← hy] using hz
    rw [Finset.sum_add_distrib] at r
    linarith
  have eq := hy j
  have smaller := Nat.find_min' existsP
    (show P (y j).natAbs from ⟨y,h,by omega,rfl⟩)
  omega

theorem odd_period [Fintype K] (pos : ∀ i, 0 < d i) (inj : Function.Injective d)
    (dep : ¬LinearIndependent ℤ d) :
    ∃ k, ∃ n : ℕ, ¬Even n ∧ (n : ℝ) * d k ∈ periods d k := by
  obtain ⟨z,hz,k,hk⟩ := odd_relation dep
  refine ⟨k,(z k).natAbs,by simpa using hk,?_⟩
  have h := relation_period pos inj z hz k
  rw [zsmul_eq_mul] at h
  rcases le_total 0 (z k) with hp | hn
  · rwa [← Int.cast_natCast (R := ℝ) (z k).natAbs,Int.natCast_natAbs,abs_of_nonneg hp]
  rw [← Int.cast_natCast (R := ℝ) (z k).natAbs,Int.natCast_natAbs,abs_of_nonpos hn,Int.cast_neg,neg_mul]
  exact (periods d k).neg_mem h

assert_kernel_only odd_relation
assert_kernel_only odd_period
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

