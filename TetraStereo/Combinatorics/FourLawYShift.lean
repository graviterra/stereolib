import TetraStereo.Combinatorics.FourLawYPrime

namespace TetraStereo.Four.Law.Spectral.Split
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}

/-- A frequency detecting an involution carries the entire 2-part.
Shifting it by an even character times the odd part of the group order
stays in the same rational orbit. -/
theorem shift [IsAddCyclic G] (card : Fintype.card G = 2^a*m) (odd : Odd m)
    (z : G) (hz : z+z = 0) (ht : t z = -1) (hs : s z = 1) :
    ∃ u : ℕ, u.Coprime (Fintype.card G) ∧ u • t = t + m • s := by
  let e := zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic G)
  haveI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let g := e 1
  have hg (b : G) : ∃ j : ℕ, j • g = b := by
    refine ⟨(e.symm b).val,?_⟩
    unfold g
    rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val,e.apply_symm_apply]
  have kill (u : AddChar G ℂ) : ((m • u) g)^(2^a) = 1 := by
    rw [AddChar.nsmul_apply,← pow_mul,mul_comm,← card,← u.map_nsmul_eq_pow,card_nsmul_eq_zero]
    simp
  have ord : orderOf ((m • t) g) = 2^a := by
    obtain ⟨r,hr,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (orderOf_dvd_iff_pow_eq_one.mpr (kill t))
    suffices r = a by rw [he,this]
    by_contra bad
    obtain ⟨n,hn⟩ := hg z
    have d : 2^a*m ∣ 2*n := by
      rw [← card,← Nat.card_eq_fintype_card,← ZMod.addOrderOf_one (Nat.card G),
        addOrderOf_dvd_iff_nsmul_eq_zero]
      apply e.injective
      rw [map_nsmul,map_zero,mul_smul,show e 1 = g from rfl,hn,two_smul,hz]
    have d' : 2^r ∣ n :=
      (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
        ((show 2*2^r ∣ 2^a*m from dvd_mul_of_dvd_left
          (by rw [mul_comm,← pow_succ];exact pow_dvd_pow _ (by omega)) _).trans d)
    rw [← he,orderOf_dvd_iff_pow_eq_one,← AddChar.map_nsmul_eq_pow,hn,
      AddChar.nsmul_apply,ht,odd.neg_one_pow] at d'
    norm_num at d'
  haveI : NeZero ((2:ℕ)^a) := ⟨by positivity⟩
  have prim : IsPrimitiveRoot ((m • t) g) (2^a) := IsPrimitiveRoot.iff_orderOf.mpr ord
  obtain ⟨b,_,hb⟩ := prim.eq_pow_of_pow_eq_one (kill s)
  have eq : b • (m • t) = m • s := by
    ext w
    obtain ⟨j,rfl⟩ := hg w
    rw [AddChar.nsmul_apply,AddChar.map_nsmul_eq_pow,AddChar.map_nsmul_eq_pow,pow_right_comm,hb]
  have ev : Even b := by
    rcases Nat.even_or_odd b with h|h
    · exact h
    have val := congrArg (fun u : AddChar G ℂ => u z) eq
    simp only [AddChar.nsmul_apply,ht,hs,odd.neg_one_pow,h.neg_one_pow,one_pow] at val
    norm_num at val
  refine ⟨b*m+1,?_,by rw [succ_nsmul,mul_smul,eq,add_comm]⟩
  rw [card,Nat.coprime_mul_iff_right]
  refine ⟨Nat.prime_two.coprime_pow_of_not_dvd ?_,?_⟩
  · obtain ⟨j,hj⟩ := ev.mul_right m
    omega
  rw [add_comm,Nat.coprime_add_mul_right_left]
  simp

assert_kernel_only shift

end
end TetraStereo.Four.Law.Spectral.Split
