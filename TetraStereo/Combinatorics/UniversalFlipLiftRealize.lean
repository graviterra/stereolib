import TetraStereo.Combinatorics.UniversalFlipLiftGram
import Mathlib.Analysis.Matrix.Order

/-!
# A canonical realization of a four-site squared distance table

Site zero is the origin. Rows of the unique positive semidefinite
square root give the other three sites. No division by lengths or
angles is needed, so this includes all ranks.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Shape

open HexagonStrip
open scoped InnerProductSpace MatrixOrder Matrix

noncomputable section

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def fromRows (A : Mat3) : Fin 4 → V :=
  Fin.cases 0 fun i => WithLp.toLp 2 (A i)

@[simp] theorem fromRows_zero (A : Mat3) : fromRows A 0 = 0 := rfl

@[simp] theorem fromRows_succ (A : Mat3) (i : Fin 3) :
    fromRows A i.succ = WithLp.toLp 2 (A i) := rfl

theorem fromRows_volume (A : Mat3) : volumeAt 0 (fromRows A) 1 2 3 = A.det := by
  rw [volumeAt,fromRows_zero,sub_zero,sub_zero,sub_zero]
  change HexagonStrip.det (WithLp.toLp 2 (A 0)) (WithLp.toLp 2 (A 1))
    (WithLp.toLp 2 (A 2)) = _
  simp [HexagonStrip.det,Matrix.det_fin_three]
  ring

theorem fromRows_inner {A : Mat3} (hA : A.PosSemidef) (i j : Fin 3) :
    ⟪fromRows (CFC.sqrt A) i.succ,fromRows (CFC.sqrt A) j.succ⟫_ℝ = A i j := by
  have h : CFC.sqrt A * (CFC.sqrt A)ᴴ = A := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,CFC.sqrt_mul_sqrt_self A hA.nonneg]
  rw [← congrArg (fun B : Mat3 => B i j) h]
  simp [Matrix.mul_apply,PiLp.inner_apply,mul_comm]

def canonical (s : Fin 4 → Fin 4 → ℝ) := fromRows (CFC.sqrt (gramOf s))

variable (s : Fin 4 → Fin 4 → ℝ) (symm : ∀ i j, s i j = s j i)
  (zero : ∀ i, s i i = 0) (h : (gramOf s).PosSemidef)
include symm zero h

theorem canonical_dist (i j : Fin 4) :
    ‖canonical s i - canonical s j‖^2 = s i j := by
  have diag (k : Fin 3) : ‖canonical s k.succ‖^2 = s 0 k.succ := by
    rw [canonical,← real_inner_self_eq_norm_sq,fromRows_inner h,gramOf,Matrix.of_apply,zero]
    ring
  have origin : canonical s 0 = 0 := rfl
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [zero]
  · rw [origin,zero_sub,norm_neg,diag]
  · rw [origin,sub_zero,diag,symm]
  · rw [norm_sub_sq_real,diag,diag,canonical,fromRows_inner h,gramOf,Matrix.of_apply]
    ring

theorem realize_of_psd : ∃ p : Fin 4 → V, ∀ i j, ‖p i-p j‖^2 = s i j :=
  ⟨canonical s,canonical_dist s symm zero h⟩

assert_kernel_only fromRows_volume
assert_kernel_only fromRows_inner
assert_kernel_only canonical_dist
assert_kernel_only realize_of_psd

end
end TetraStereo.Combinatorics.UniversalStereo.Shape
