import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Max

/-!
# Graviterra — lifting a high power past one cyclic quotient direction

Choose a longest cyclic direction in the quotient. A multiple of its
generator divisible by 2^h in the quotient is already divisible by 2^h
along that cyclic direction. This is the only divisibility needed for
the denominator argument.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A : Type} [AddCommGroup A] {N h k : ℕ}

def Killed (N : ℕ) (A : Type) [AddCommGroup A] : Prop := ∀ a : A, (2^N : ℕ) • a = 0

theorem longest [Finite A] (hN : Killed N A) (D : AddSubgroup A) :
    ∃ u : A, ∃ k ≤ N, addOrderOf (QuotientAddGroup.mk' D u) = 2^k ∧
      ∀ x : A, (2^k : ℕ) • QuotientAddGroup.mk' D x = 0 := by
  letI := Fintype.ofFinite A
  let q := QuotientAddGroup.mk' D
  have hp (a : A) : ∃ j ≤ N, addOrderOf (q a) = 2^j := by
    rw [← Nat.dvd_prime_pow Nat.prime_two,addOrderOf_dvd_iff_nsmul_eq_zero,
      ← map_nsmul,hN,map_zero]
  choose d hd using hp
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  refine ⟨u,d u,(hd u).1,(hd u).2,fun x => ?_⟩
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero,(hd x).2]
  exact pow_dvd_pow _ (hu x (Finset.mem_univ _))

theorem peel {D : AddSubgroup A} {u x : A} (hk : h ≤ k)
    (ho : addOrderOf (QuotientAddGroup.mk' D u) = 2^k)
    (hx : (2^k : ℕ) • QuotientAddGroup.mk' D x = 0)
    (he : (2^h : ℕ) • x ∈ AddSubgroup.zmultiples u ⊔ D) :
    ∃ z ∈ AddSubgroup.zmultiples u, (2^h : ℕ) • (x-z) ∈ D := by
  let q := QuotientAddGroup.mk' D
  obtain ⟨z,hz,y,hy,hyz⟩ := AddSubgroup.mem_sup.mp he
  obtain ⟨a,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  have cast (j : ℕ) : (2:ℤ)^j = ↑((2:ℕ)^j) := by simp
  have hm : (2:ℤ)^h • q x = a • q u := by
    rw [cast,natCast_zsmul,← map_nsmul,← hyz,map_add,map_zsmul,
      show q y = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hy,add_zero]
  have hd : ((2 : ℤ)^(k-h) * 2^h) ∣ (2:ℤ)^(k-h) * a := by
    rw [← pow_add,Nat.sub_add_cancel hk,cast k,← ho,
      addOrderOf_dvd_iff_zsmul_eq_zero,mul_smul,← hm,← mul_smul,
      ← pow_add,Nat.sub_add_cancel hk,cast k,natCast_zsmul]
    exact hx
  obtain ⟨b,hb⟩ := (mul_dvd_mul_iff_left (pow_ne_zero (k-h) (by decide : (2:ℤ) ≠ 0))).mp hd
  refine ⟨b • u,AddSubgroup.mem_zmultiples_iff.mpr ⟨b,rfl⟩,?_⟩
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change q _ = 0
  rw [map_nsmul,map_sub,map_zsmul,smul_sub,sub_eq_zero]
  simpa only [← natCast_zsmul,Int.natCast_pow,Nat.cast_ofNat,hb,mul_smul] using hm

#print axioms longest
#print axioms peel

end Graviterra.Hat.Arithmetic
