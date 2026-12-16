import TetraStereo.Combinatorics.FourLawPAlias

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

/-- On a cyclic group of order twice a prime power, any two characters
that detect the involution generate nested subgroups of the dual. -/
theorem comparable [IsAddCyclic G] {m : ℕ} (card : Fintype.card G = 2*q^m)
    (hq : q.Prime) (s t : AddChar G ℂ) (hs : q^m • s ≠ 0) (ht : q^m • t ≠ 0) :
    (∃ j : ℕ, j • s = t) ∨ (∃ j : ℕ, j • t = s) := by
  let e := zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic G)
  haveI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let g := e 1
  have hg (a : G) : ∃ j : ℕ, j • g = a := by
    refine ⟨(e.symm a).val,?_⟩
    unfold g
    rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val,e.apply_symm_apply]
  have shape (u : AddChar G ℂ) (hu : q^m • u ≠ 0) :
      ∃ r : ℕ, orderOf (u g) = 2*q^r := by
    have dvd : orderOf (u g) ∣ 2*q^m := by
      rw [← card,orderOf_dvd_iff_pow_eq_one,← u.map_nsmul_eq_pow,card_nsmul_eq_zero]
      simp
    by_cases h : 2 ∣ orderOf (u g)
    · obtain ⟨d,hd⟩ := h
      rw [hd,Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at dvd
      obtain ⟨r,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp dvd
      exact ⟨r,hd⟩
    have kill := orderOf_dvd_iff_pow_eq_one.mp
      ((Nat.prime_two.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left dvd)
    exfalso
    apply hu
    ext a
    obtain ⟨j,rfl⟩ := hg a
    rw [AddChar.nsmul_apply,AddChar.map_nsmul_eq_pow,pow_right_comm,kill]
    simp
  have dep (u v : AddChar G ℂ) (d : orderOf (v g) ∣ orderOf (u g)) :
      ∃ j : ℕ, j • u = v := by
    haveI : NeZero (orderOf (u g)) := ⟨(root_order u g).ne'⟩
    have h : IsPrimitiveRoot (u g) (orderOf (u g)) := IsPrimitiveRoot.iff_orderOf.mpr rfl
    obtain ⟨j,_,hj⟩ := h.eq_pow_of_pow_eq_one (orderOf_dvd_iff_pow_eq_one.mp d)
    refine ⟨j,?_⟩
    ext a
    obtain ⟨b,rfl⟩ := hg a
    rw [AddChar.nsmul_apply,AddChar.map_nsmul_eq_pow,AddChar.map_nsmul_eq_pow,pow_right_comm,hj]
  obtain ⟨i,hi⟩ := shape s hs
  obtain ⟨j,hj⟩ := shape t ht
  rcases le_total i j with h|h
  · exact .inr (dep t s (by rw [hi,hj]; exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ h)))
  · exact .inl (dep s t (by rw [hi,hj]; exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ h)))

assert_kernel_only comparable

end Spectral

end Law

end
end TetraStereo.Four
