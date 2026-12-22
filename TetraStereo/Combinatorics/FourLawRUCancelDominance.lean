import TetraStereo.KernelOnly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- A strict diagonal excess forces torsion in *any* abelian group, by the
adjugate identity. No choice of embedding or norm on that group is needed. -/
theorem excess_torsion {J A : Type} [Fintype J] [AddCommGroup A]
    (R : J → A) (a b : J → J) {n : ℕ} (hn : 2 < n)
    (step : ∀ i, n • R i = R (a i) + R (b i)) (j : J) :
    ∃ k : ℕ, 0 < k ∧ k • R j = 0 := by
  let M : Matrix J J ℤ := Matrix.of fun i l =>
    (if i = l then (n : ℤ) else 0) - (if a i = l then 1 else 0) - (if b i = l then 1 else 0)
  have van (i : J) : ∑ l, M i l • R l = 0 := by
    simp [M,sub_smul,ite_smul,sum_sub_distrib,step]
  have regular : M.det ≠ 0 := by
    let T := (Int.castRingHom ℚ).mapMatrix M
    have val (v : J → ℚ) (i : J) :
        T.mulVec v i = n * v i - v (a i) - v (b i) := by
      simp [Matrix.mulVec,dotProduct,T,M,sub_mul,ite_mul,sum_sub_distrib,Int.cast_ite]
    have inj : Function.Injective T.mulVec := by
      intro v w h
      obtain ⟨i,_,max⟩ := exists_max_image univ (fun l => |v l - w l|) ⟨j,mem_univ j⟩
      have eq := congrFun h i
      rw [val,val] at eq
      have e : (n:ℚ)*(v i-w i) = (v (a i)-w (a i)) + (v (b i)-w (b i)) := by linarith
      have bound := abs_add_le (v (a i)-w (a i)) (v (b i)-w (b i))
      rw [← e,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at bound
      have pos : (2:ℚ) < n := by exact_mod_cast hn
      have sm : |v i-w i| ≤ 0 := by
        by_contra! bad
        linarith [max (a i) (mem_univ _),max (b i) (mem_univ _),mul_lt_mul_of_pos_right pos bad]
      funext l
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (max l (mem_univ l)) sm))
    have nz := (T.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero
    intro z
    exact nz (by unfold T; rw [← RingHom.map_det,z,map_zero])
  have h : M.det • R j = 0 := by
    calc
      _ = ∑ l, (M.det • (1 : Matrix J J ℤ)) j l • R l := by
        simp [Matrix.one_apply,ite_smul]
      _ = ∑ i, M.adjugate j i • ∑ l, M i l • R l := by
        rw [← Matrix.adjugate_mul]
        simp only [Matrix.mul_apply,sum_smul,mul_smul,smul_sum]
        exact sum_comm
      _ = 0 := by simp [van]
  refine ⟨M.det.natAbs,Int.natAbs_pos.mpr regular,?_⟩
  exact natAbs_nsmul_eq_zero.mpr h

assert_kernel_only excess_torsion
end
end TetraStereo.Four.Law.Spectral.Binary
