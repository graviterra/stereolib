import TetraStereo.Combinatorics.UniversalMolClarSixDoublePrice

/-! # Reversing bounded coefficient rows for the tangent at infinity
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {D : Type*} [TopologicalSpace D] {n : ℕ}
  {U : D → Boxed n} {z : ℂ}

def flip (u : Boxed n) : Boxed n := fun i => u i.rev

theorem flip_cont (h : Continuous U) : Continuous fun t => flip (U t) :=
  continuous_pi fun i => (continuous_apply i.rev).comp h

theorem flip_coeff (u : Boxed n) (i : ℕ) (a : i ≤ n) :
    (body (flip u)).coeff i = (body u).coeff (n-i) := by
  let j : Fin (n+1) := ⟨i,Nat.lt_succ_of_le a⟩
  have t : j.rev.val = n-i := by rw [Fin.val_rev];dsimp [j];omega
  rw [←t,body_coeff u j.rev]
  exact body_coeff (flip u) j

theorem flip_origin (u v : Boxed n) :
    divided (flip u) (flip v) 0 = minor (body u) (body v) n (n-1) := by
  rw [divided_origin,minor,minor]
  by_cases p : 0 < n
  · rw [flip_coeff _ _ (Nat.zero_le n),flip_coeff _ _ p,
      flip_coeff _ _ (Nat.zero_le n),flip_coeff _ _ p,Nat.sub_zero]
  have e : n = 0 := by omega
  have l (w : Boxed n) : (body w).coeff 1 = 0 :=
    coeff_eq_zero_of_natDegree_lt ((body_degree w).trans_lt (by omega))
  rw [l,l,mul_zero,mul_zero,sub_zero,show n-1 = n by omega,mul_comm,sub_self]

theorem flip_eval (u : Boxed n) (h : z ≠ 0) :
    (body (flip u)).eval z⁻¹ = (z^n)⁻¹ * (body u).eval z := by
  rw [body_eval,body_eval,mul_sum]
  refine sum_bij' (fun i _ => i.rev) (fun i _ => i.rev)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun _ _ => Fin.rev_rev _) (fun _ _ => Fin.rev_rev _) ?_
  intro i _
  rw [show i.rev.val = n-i.val by rw [Fin.val_rev];omega,
    pow_sub₀ z h (Nat.le_of_lt_succ i.isLt),inv_pow,flip]
  field_simp

theorem flip_secant (u v : Boxed n) (a : 0 < z.im)
    (t : secant (body u) (body v) z (conj z) = 0) :
    divided (flip u) (flip v) z⁻¹ = 0 := by
  have h : z ≠ 0 := fun e => a.ne' (by rw [e,Complex.zero_im])
  have b : conj z ≠ 0 := by simpa using h
  have p : conj z⁻¹ - z⁻¹ ≠ 0 := by
    rw [map_inv₀]
    exact sub_ne_zero.mpr (inv_injective.ne (Complex.conj_eq_iff_im.not.mpr a.ne'))
  apply mul_left_cancel₀ p
  rw [mul_zero,divided_mul,secant,map_inv₀,flip_eval u h,flip_eval u b,flip_eval v h,flip_eval v b]
  unfold secant at t
  linear_combination (z^n)⁻¹ * ((conj z)^n)⁻¹ * t

assert_kernel_only flip_origin
assert_kernel_only flip_secant
end
end TetraStereo.Clar.Six.Double
