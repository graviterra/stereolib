import TetraStereo.Engine.RingRotorSplitMatrixLevel

/-! # Exact correction of the kick reconstructed from the reported positions -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}


namespace Planar
variable {S : Model (Fin 2)} (H : S.Planar ρ α σ axis)
    (x : Phase (Fin 2)) (q r : Record (Fin 2))
include H

def amended (n : ℕ) := S.u x + ∑ j ∈ range n,
  ((-1:ℝ)^(j+1)) • H.inverse (j+1) (S.cell j (q j) - S.cell j (r j))

theorem amended_identity (n : ℕ) :
    H.amended x q r n =
      ((-1:ℝ)^n) • H.inverse n (S.level x q n - S.level S.reference r n) := by
  have he (L : Plane →L[ℝ] ℝ) :
      L (H.amended x q r n) = H.inverseRow L n (S.level x q n - S.level S.reference r n) := by
    rw [map_sub,H.scalar_level,H.scalar_level,S.u_reference,map_zero,zero_add,add_sub_assoc,
      ← sum_sub_distrib,amended,map_add,map_sum]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    rw [← map_sub,inverseRow,map_smul]
    rfl
  ext i
  simpa [inverseRow] using he (EuclideanSpace.proj i)

theorem report_delta (w : Bath (Fin 2)) (n : ℕ) (i : Fin 2) :
    S.read S.reference r (i,n+1) - w (i,n+1) =
      (S.nearby n (r n) (r (n+1)) -
        S.nearby n (S.positions x w n) (S.positions x w (n+1))) i +
      (-1:ℝ)^(n+1) * S.T (n+1) (H.amended x (S.positions x w) r n) i := by
  let q := S.positions x w
  have he : S.P n (H.amended x q r n) =
      ((-1:ℝ)^n) • (S.level x q n - S.level S.reference r n) := by
    rw [H.amended_identity,map_smul,H.cancel_right]
  have hw : w (i,n+1) = S.read x q (i,n+1) := congrFun (S.recover x w).symm _
  rw [hw,read,read,S.decomposed,S.decomposed,T]
  change _ = (S.nearby n (r n) (r (n+1)) - S.nearby n (q n) (q (n+1))) i +
    (-1:ℝ)^(n+1) * (S.noise (n+1)).symm ((S.D (n+1)+S.R (n+1))
      (S.P n (H.amended x q r n))) i
  rw [he,pow_succ,mul_neg_one]
  simp only [map_smul,PiLp.smul_apply,smul_eq_mul,PiLp.add_apply,map_sub,PiLp.sub_apply]
  rw [neg_mul,← mul_assoc,← sq,← pow_mul, Nat.mul_comm,pow_mul,neg_one_sq,one_pow]
  ring

assert_kernel_only amended_identity
assert_kernel_only report_delta
end Planar
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
