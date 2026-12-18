import TetraStereo.Combinatorics.UniversalMolClarTorusConvex

/-! # Fourier phases on an arbitrary number of active labels

A full orthogonal family need not use a power-of-two support.
The discrete Fourier phases apply to every positive support size.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
variable {h n : ℕ} {w : Label h → ℂ}

def cyclePhase (i : Fin n) : ℂ :=
  Complex.exp ((i.val : ℂ) / n * (2 * Real.pi * Complex.I))

theorem phase_cycle (i : Fin n) : cyclePhase i ^ n = 1 := by
  have nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := i.isLt;omega)
  rw [cyclePhase,← Complex.exp_nat_mul,
    show (n:ℂ) * (i.val / (n:ℂ) * (2 * Real.pi * Complex.I)) =
      i.val * (2 * Real.pi * Complex.I) by field_simp,
    Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]

theorem phase_unit (i : Fin n) : Complex.normSq (cyclePhase i) = 1 := by
  rw [cyclePhase,← Complex.sq_norm]
  have e : (i.val:ℂ) / n * (2 * Real.pi * Complex.I) =
      (((i.val:ℝ)/n * (2*Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e,Complex.norm_exp_ofReal_mul_I,one_pow]

theorem phase_separates {i j : Fin n} (e : cyclePhase i = cyclePhase j) : i = j := by
  have nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := i.isLt;omega)
  have m : cyclePhase i / cyclePhase j = 1 := by
    rw [e,cyclePhase,div_self (Complex.exp_ne_zero _)]
  rw [cyclePhase,cyclePhase,← Complex.exp_sub,Complex.exp_eq_one_iff] at m
  obtain ⟨k,t⟩ := m
  rw [← sub_mul,← sub_div] at t
  have w := mul_right_cancel₀ (show (2*Real.pi*Complex.I:ℂ) ≠ 0 from
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) t
  have z : ((i.val:ℤ)-j.val) = (n:ℤ)*k := by
    rw [mul_comm]
    exact_mod_cast (div_eq_iff nz).mp w
  have d : (n:ℤ) ∣ ((i.val:ℤ)-j.val) := ⟨_,z⟩
  have u := Int.eq_zero_of_abs_lt_dvd d (by rw [abs_lt];omega)
  exact Fin.ext (by omega)

theorem phase_sum (i j : Fin n) :
    (∑ k : Fin n, conj (cyclePhase i ^ k.val) * cyclePhase j ^ k.val) =
      if i = j then (n : ℂ) else 0 := by
  let z := conj (cyclePhase i) * cyclePhase j
  have a : z ^ n = 1 := by
    simp [z,mul_pow,← map_pow,phase_cycle]
  have b : conj (cyclePhase i) * cyclePhase i = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,phase_unit,Complex.ofReal_one]
  simp only [map_pow,← mul_pow]
  change (∑ k : Fin n, z^k.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => z^k)]
  by_cases d : i = j
  · simp [z,d,(show conj (cyclePhase j) * cyclePhase j = 1 by rwa [d] at b)]
  have q : z ≠ 1 := fun eq => d (phase_separates (mul_left_cancel₀
    (left_ne_zero_of_mul (b.symm ▸ one_ne_zero)) (b.trans eq.symm)))
  rw [if_neg d,geom_sum_eq q,a,sub_self,zero_div]

theorem sum_active {R : Type*} [AddCommMonoid R] (e : Fin n ≃ Active w)
    (f : Label h → R) (z : ∀ s, w s = 0 → f s = 0) :
    ∑ s, f s = ∑ i : Fin n, f (e i).val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun s => w s ≠ 0)]
  have y : (∑ s : {s : Label h // ¬w s ≠ 0}, f s.val) = 0 :=
    sum_eq_zero fun s _ => z _ (not_ne_iff.mp s.property)
  rw [y,add_zero]
  exact (Equiv.sum_comp e (fun s => f s.val)).symm

def harmonic (e : Fin n ≃ Active w) (i : Fin n) (s : Label h) : ℂ :=
  if t : w s ≠ 0 then w s * cyclePhase i ^ (e.symm ⟨s,t⟩).val else 0

theorem harmonic_entry (e : Fin n ≃ Active w) (i j : Fin n) :
    harmonic e i (e j).val = w (e j).val * cyclePhase i ^ j.val := by
  simp [harmonic,(e j).property]

theorem harmonic_moduli (e : Fin n ≃ Active w) (i : Fin n) :
    sameModuli w (harmonic e i) := by
  intro s
  unfold harmonic
  split
  · simp only [map_mul,map_pow,phase_unit,one_pow,mul_one]
  next z => rw [not_ne_iff.mp z]

assert_kernel_only phase_sum
assert_kernel_only harmonic_moduli
end
end TetraStereo.Clar.Torus
