import TetraStereo.Combinatorics.FourLawQDivide

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Multiplier
open Select
open scoped Classical
variable {n : ℕ} [NeZero n]

variable {D : R n} {h : ℕ} {r : ℤ}

def excess (D : R n) (r : ℤ) (u : Dir n) : R n :=
  move u D * move (-1) D - r • allSites n

def Regular (D : R n) (h : ℕ) (r : ℤ) :=
  D * move (-1) D = (h:ℤ) • (1:R n) + r • allSites n

theorem total_move (u : Dir n) (D : R n) : move u D * allSites n = D * allSites n := by
  have e := congrArg (move u) (times_all D)
  rw [map_mul,move_all,map_zsmul,move_all] at e
  exact e.trans (times_all D).symm

theorem Regular.total (reg : Regular D h r) (u : Dir n) :
    excess D r u * allSites n = (h:ℤ) • allSites n := by
  unfold excess
  rw [sub_mul,mul_right_comm,total_move,mul_right_comm,reg,add_mul,add_sub_cancel_right,
    smul_mul_assoc,one_mul]

theorem Regular.action (reg : Regular D h r) (u : Dir n) :
    excess D r u * D = (h:ℤ) • move u D := by
  unfold excess
  rw [sub_mul,mul_assoc,mul_comm (move (-1) D),reg,mul_add,mul_smul_comm,mul_one,
    mul_smul_comm,total_move,smul_mul_assoc,mul_comm (allSites n),add_sub_cancel_right]

/-- Centered overlap polynomials compose with one common scalar factor. -/
theorem Regular.compose (reg : Regular D h r) (u v : Dir n) :
    excess D r u * move u (excess D r v) = (h:ℤ) • excess D r (u*v) := by
  have e : excess D r u * move u (move (-1) D) = (h:ℤ) • move (-1) D := by
    have z := congrArg (move u) reg
    rw [map_mul,map_add,map_zsmul,map_zsmul,map_one,move_all] at z
    unfold excess
    rw [sub_mul,mul_right_comm,z,add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,
      smul_mul_assoc,mul_comm (allSites n) (move u _),total_move,
      mul_comm (allSites n) (move (-1) _),add_sub_cancel_right]
  rw [show excess D r v = move v D * move (-1) D - r • allSites n by rfl,map_sub,map_mul,map_zsmul,move_all,move_move,mul_sub,
    mul_left_comm (excess _ _ _),e,mul_smul_comm,mul_smul_comm,reg.total,
    smul_comm r,← smul_sub]
  rfl

assert_kernel_only Regular.compose

end Multiplier
end Spectral

end Law

end
end TetraStereo.Four
