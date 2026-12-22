import TetraStereo.Combinatorics.FourLawCycSix

/-! Six consecutive occupied cosets among 24 on the 73-site ring. -/

namespace TetraStereo.Four.Law.Spectral.Binary.Cyclic.At73
open Finset Midpoint
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
local instance : Fact (Nat.Prime 73) := ⟨by decide⟩

/-- The three rows list the first six powers of 5 multiplied by 1, 8 and 64. -/
def sample (i : ZMod 73) : Bool :=
  [1,5,25,52,41,59,
   8,40,54,51,36,34,
   64,28,67,43,69,53].contains i.val

theorem generator : IsPrimitiveRoot (5 : ZMod 73) 72 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
  intro p hp hd
  rw [show 72 = 2^3*3^2 by decide] at hd
  rcases hp.dvd_mul.mp hd with a|a
  · have h := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow a)
    subst p
    decide +kernel
  have h := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow a)
  subst p
  decide +kernel

theorem symmetry_order : orderOf (8 : ZMod 73) = 3 := by
  have h : (5 : ZMod 73)^24 = 8 := by decide +kernel
  rw [← h]
  exact IsPrimitiveRoot.iff_orderOf.mp (generator.pow (by decide) (by decide))

theorem size : (ones sample).card = 18 := by decide +kernel
theorem centered : ∑ a ∈ ones sample, a = 0 := by decide +kernel
theorem stable : dilate 8 (ones sample) = ones sample := by decide +kernel

/-- Exactly the cosets numbered zero through five occur. -/
theorem occupied : ∀ j : ZMod 24, (5 : ZMod 73)^j.val ∈ ones sample ↔ j.val < 6 := by
  decide +kernel

abbrev list73 : ZMod 24 → ℂ := cosets (ones sample) 5

theorem geometric (η : ℂ) (k : ℕ) :
    fourier list73 η k = ∑ j ∈ range 6, (η^k)^j := by
  simp only [fourier,list73,cosets,occupied,ite_mul,one_mul,zero_mul,← sum_filter]
  apply sum_bij (fun j _ => j.val)
  · exact fun _ hj => mem_range.mpr (mem_filter.mp hj).2
  · exact fun _ _ _ _ h => ZMod.val_injective 24 h
  · intro j hj
    have lt := mem_range.mp hj
    have e : (j : ZMod 24).val = j := ZMod.val_natCast_of_lt (by omega)
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,by rwa [e]⟩,e⟩
  intro j _
  rw [pow_mul]

theorem missing {η : ℂ} (root : IsPrimitiveRoot η 24) (k : ℕ) (hk : ¬ 24 ∣ k) :
    fourier list73 η k = 0 ↔ 24 ∣ k*6 := by
  have ne : η^k ≠ 1 := mt (root.pow_eq_one_iff_dvd k).mp hk
  rw [geometric,← mul_eq_zero_iff_left (sub_ne_zero.mpr ne),mul_geom_sum,sub_eq_zero,
    ← pow_mul,root.pow_eq_one_iff_dvd]

theorem spectrum {η : ℂ} (root : IsPrimitiveRoot η 24) :
    fourier list73 η 1 * fourier list73 η 2 ≠ 0 ∧
    fourier list73 η 4 = 0 ∧ fourier list73 η 8 = 0 := by
  rw [ne_eq,mul_eq_zero,missing root 1 (by decide),missing root 2 (by decide),
    missing root 4 (by decide),missing root 8 (by decide)]
  decide

theorem witness {η : ℂ} (root : IsPrimitiveRoot η 24) : Symmetric sample 8 5 24 η :=
  ⟨by rw [size]; decide, by rw [size]; decide, centered, by decide, stable,
   by rw [symmetry_order]; decide, by rw [symmetry_order]; decide,
   by rw [symmetry_order], by decide, generator, root, (spectrum root).1⟩

theorem recovered (w : ZMod 73 → Bool) :
    parityCounts 6 sample = parityCounts 6 w ↔ sample ∈ views w :=
  six_offsets (by decide) (self_mem sample)
    (witness (Complex.isPrimitiveRoot_exp 24 (by decide))) w

assert_kernel_only occupied
assert_kernel_only spectrum
assert_kernel_only witness
assert_kernel_only recovered
#print axioms recovered

end
end TetraStereo.Four.Law.Spectral.Binary.Cyclic.At73
