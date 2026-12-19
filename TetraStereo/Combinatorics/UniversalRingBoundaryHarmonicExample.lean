import TetraStereo.Combinatorics.UniversalRingBoundaryHarmonicCross

/-!
# A four-cycle needs the mixed tests

The two frequencies have orders 2 and 4. They separately admit a
reflection but require incompatible indices. A second pair demonstrates
loss of alignment even if both individual readings are retained exactly.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Harmonic.Example
open Complex (I)

theorem orders : orderOf (-1 : ℂ) = 2 ∧ orderOf I = 4 := by
  refine ⟨orderOf_eq_prime (by norm_num) (by norm_num),?_⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by norm_num [Complex.I_sq]) Complex.I_pow_four

private theorem odd : I * star (1+I) = 1+I := by
  rw [Complex.star_def,map_add,map_one,Complex.conj_I,mul_add,mul_one,mul_neg,
    Complex.I_mul_I,neg_neg,add_comm]

theorem individual :
    measure 2 1 ∈ frontier (Set.range (measure 2)) ∧
    measure 4 (1+I) ∈ frontier (Set.range (measure 4)) := by
  constructor
  · exact (boundary_iff (by decide : 0 < 2) _).mpr ⟨1,one_pow _,by simp⟩
  · exact (boundary_iff (by decide : 0 < 4) _).mpr ⟨I,Complex.I_pow_four,odd⟩

theorem incompatible :
    ¬ ∃ k : ℕ, Fits (-1) 1 k ∧ Fits I (1+I) k := by
  rintro ⟨k,h,e⟩
  have nz : 1+I ≠ 0 := by
    intro bad
    have t := congrArg Complex.re bad
    norm_num at t
  have eq : I^k = I := mul_right_cancel₀ (star_ne_zero.mpr nz) (e.trans odd.symm)
  have even : (-1 : ℂ)^k = 1 := by simpa [Fits] using h
  rw [← Complex.I_sq, ← pow_mul, Nat.mul_comm, pow_mul, eq, Complex.I_sq] at even
  norm_num at even

theorem mixed_fails :
    Matched (-1) I 1 2 ∧ mixed 1 2 1 (1+I) = -(2*I) ∧
    measure 1 (mixed 1 2 1 (1+I)) ∉ frontier (Set.range (measure 1)) := by
  have eq : mixed 1 2 1 (1+I) = -(2*I) := by
    rw [mixed,one_pow,one_mul,add_sq,Complex.I_sq,one_pow,mul_one,
      add_right_comm,add_neg_cancel,zero_add,Complex.star_def,map_mul,Complex.conj_I,
      map_ofNat,mul_neg]
  refine ⟨⟨by decide,by decide,by rw [pow_one,Complex.I_sq],?_⟩,eq,?_⟩
  · rw [pow_one,orders.1,orders.2]
    decide
  · rw [eq,boundary_iff Nat.zero_lt_one, ← pow_iff Nat.zero_lt_one, pow_one, pow_one,
      eq_comm, Complex.star_def, Complex.conj_eq_iff_im]
    norm_num

/-- Two equal-frequency channels have exactly the same individual
readings as two compatible channels, yet they share no axis. -/
theorem identical_readings :
    measure 4 I = measure 4 1 ∧
    (∃ k : Fin 4, Fits I 1 k.val ∧ Fits I 1 k.val) ∧
    ¬ ∃ k : Fin 4, Fits I 1 k.val ∧ Fits I I k.val := by
  refine ⟨by simp [measure,Complex.I_pow_four],⟨0,by simp [Fits]⟩,?_⟩
  rintro ⟨k,h,e⟩
  have eq : I^k.val = 1 := by simpa [Fits] using h
  unfold Fits at e
  rw [eq,one_mul,Complex.star_def,Complex.conj_eq_iff_im] at e
  norm_num at e

assert_kernel_only orders
assert_kernel_only individual
assert_kernel_only incompatible
assert_kernel_only mixed_fails
assert_kernel_only identical_readings

end TetraStereo.Combinatorics.RingBoundary.Harmonic.Example

