import TetraStereo.Gaussian.HatArithmeticCommutator

/-!
# Graviterra — the nearest integral scalar survives clearing denominators

If 2^j does not divide b, the image of 2^j B - b contains the image
of 2^j. Indeed a longer cyclic direction in the quotient by that image
would force 2^j to divide b. Thus introducing central denominators cannot
improve the optimum, apart from the size of the denominator kernel.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A : Type} [AddCommGroup A] [Finite A] {N : ℕ}

theorem divisible_or_large (hN : Killed N A) (B : AddMonoid.End A) (j : ℕ) (b : ℤ) :
    (2:ℤ)^j ∣ b ∨
    ((2^j : ℕ) : AddMonoid.End A).range ≤
      (((2^j : ℕ) : AddMonoid.End A) * B - (b : AddMonoid.End A)).range := by
  let D : AddMonoid.End A := ((2^j : ℕ) : AddMonoid.End A) * B - (b : AddMonoid.End A)
  let q := QuotientAddGroup.mk' D.range
  obtain ⟨u,k,_,ho,hk⟩ := longest hN D.range
  by_cases small : k ≤ j
  · right
    rintro _ ⟨x,rfl⟩
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q ((2^j : ℕ) • x) = 0
    rw [map_nsmul,← addOrderOf_dvd_iff_nsmul_eq_zero]
    exact (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hk x)).trans (pow_dvd_pow _ small)
  left
  have hs : j ≤ k := le_of_not_ge small
  have cast (r : ℕ) : (2:ℤ)^r = ↑((2:ℕ)^r) := by simp
  have hq : q ((2^j : ℕ) • B u - b • u) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (show D u ∈ D.range from ⟨u,rfl⟩)
  rw [map_sub,map_nsmul,map_zsmul,sub_eq_zero] at hq
  have hm : (2:ℤ)^j • q (B u) = b • q u := by rw [cast,natCast_zsmul,hq]
  apply (mul_dvd_mul_iff_left (pow_ne_zero (k-j) (by decide : (2:ℤ) ≠ 0))).mp
  rw [← pow_add,Nat.sub_add_cancel hs,cast k,← ho,addOrderOf_dvd_iff_zsmul_eq_zero,
    mul_smul,← hm,← mul_smul,← pow_add,Nat.sub_add_cancel hs,cast k,natCast_zsmul]
  exact hk _

theorem best_scaled (hN : Killed N A) {B : AddMonoid.End A} {a : ℤ}
    (ha : Best B a) (j : ℕ) (b : ℤ) :
    discrepancy B a ≤ Nat.card ((2^j : ℕ) : AddMonoid.End A).ker *
      Nat.card (((2^j : ℕ) : AddMonoid.End A) * B - (b : AddMonoid.End A)).range := by
  rcases divisible_or_large hN B j b with ⟨m,hm⟩ | h
  · refine (ha m).trans (card_bound (B - (m : AddMonoid.End A))
      ((2^j : ℕ) : AddMonoid.End A) _ ?_)
    intro x
    refine ⟨x,?_⟩
    change (2^j : ℕ) • B x - b • x = (2^j : ℕ) • (B x - m • x)
    rw [hm,mul_smul,show (2:ℤ)^j = ↑((2:ℕ)^j) by simp,natCast_zsmul,smul_sub]
  have h₁ : discrepancy B a ≤ Nat.card A :=
    Nat.card_le_card_of_injective _ (Subtype.val_injective
      (p := fun x => x ∈ (B - (a : AddMonoid.End A)).range))
  refine h₁.trans ?_
  rw [cardinal ((2^j : ℕ) : AddMonoid.End A),mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _
    (Set.inclusion_injective (show
      (((2^j : ℕ) : AddMonoid.End A).range : Set A) ⊆ _ from h)))

#print axioms divisible_or_large
#print axioms best_scaled

end Graviterra.Hat.Arithmetic
