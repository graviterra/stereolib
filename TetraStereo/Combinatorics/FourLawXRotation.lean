import TetraStereo.Combinatorics.FourLawXModes

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

variable {a : ZMod p} {z : ℂ}

def rotate (x : Word p) (a : ZMod p) : Word p := fun i => x (i*a)

/-- A shift of the step index is diagonal on these linear measurements. -/
theorem one_rotation (ha : IsPrimitiveRoot a (p-1)) (hz : z^(p-1) = 1) (x : Word p) :
    z * component a z (rotate x a) = component a z x := by
  let F (j : ℕ) := z^j * (raw (a^j) x : ℂ)
  have wrap : F (p-1) = F 0 := by simp [F,ha.pow_eq_one,hz]
  have eq (i : ℕ) : z * (z^i * (raw (a^i) (rotate x a) : ℂ)) = F (i+1) := by
    unfold F
    rw [← mul_assoc,← pow_succ',pow_succ a]
    rfl
  rw [expand_component,expand_component,mul_sum]
  simp_rw [eq]
  have w := (sum_range_succ' F (p-1)).symm.trans (sum_range_succ F (p-1))
  rw [wrap] at w
  exact add_right_cancel w

theorem rotation (ha : IsPrimitiveRoot a (p-1)) (hz : z^(p-1) = 1) (x : Word p)
    (m : ℕ) : z^m * component a z (rotate x (a^m)) = component a z x := by
  induction m with
  | zero => simp [show rotate x 1 = x by funext i;simp [rotate]]
  | succ m ih =>
    have e : rotate x (a^(m+1)) = rotate (rotate x (a^m)) a := by
      funext i;simp [rotate,pow_succ' a,mul_assoc]
    rw [pow_succ,e,mul_assoc,one_rotation ha hz,ih]

def splitTerm (x : Word p) (a : ZMod p) (z : ℂ) (u v : ℕ) (w : Word p) :=
  component a (z^u) w * component a (z^v) w /
    (component a (z^u) x * component a (z^v) x)

theorem term_value (ha : IsPrimitiveRoot a (p-1)) (hz : IsPrimitiveRoot z (p-1))
    {u v j : ℕ} (hu : component a (z^u) x ≠ 0) (hv : component a (z^v) x ≠ 0)
    (eq : z^u * z^v = z^j) (m : ℕ) :
    splitTerm x a z u v (rotate x (a^m)) = ((z^m)⁻¹)^j := by
  have nz := hz.ne_zero (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'
  have w (i : ℕ) : (z^i)^(p-1) = 1 := by rw [pow_right_comm,hz.pow_eq_one,one_pow]
  rw [splitTerm,inv_pow]
  have ne : (z^m)^j ≠ 0 := pow_ne_zero _ (pow_ne_zero _ nz)
  apply mul_left_cancel₀ ne
  rw [mul_inv_cancel₀ ne,pow_right_comm z m j,← eq,mul_pow,← mul_div_assoc,
    mul_mul_mul_comm,rotation ha (w u),rotation ha (w v),div_self (mul_ne_zero hu hv)]

assert_kernel_only term_value

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
