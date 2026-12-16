import TetraStereo.Combinatorics.FourLawFIndependent

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

/-- A shared obstruction forces all the independent coordinate changes to
carry the same prime. The order in the quotient, not the raw phase order,
is the relevant integer. -/
theorem conflict [Fintype I] {d : ℕ} (r : RankLe G d)
    (s : I → AddChar G ℂ) (t : AddChar G ℂ) (w : G)
    (bad : ∀ a : G, (∀ i, s i a = 1) → t a ≠ t w)
    (u : I → G) (ht : ∀ i, t (u i) = t w)
    (off : ∀ i j, i ≠ j → s i (u j) = 1) :
    Fintype.card I ≤ d := by
  classical
  let K : AddSubgroup G := {
    carrier := {a | ∃ b : G, (∀ i, s i b = 1) ∧ t b = t a}
    zero_mem' := ⟨0,by intro i;simp,rfl⟩
    add_mem' := by
      rintro a b ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
      exact ⟨x+y,fun i => by rw [AddChar.map_add_eq_mul,hx,hy,one_mul],
        by rw [t.map_add_eq_mul,t.map_add_eq_mul,ex,ey]⟩
    neg_mem' := by
      rintro a ⟨x,hx,ex⟩
      exact ⟨-x,fun i => by rw [AddChar.map_neg_eq_inv,hx,inv_one],
        by rw [t.map_neg_eq_inv,t.map_neg_eq_inv,ex]⟩ }
  let f := QuotientAddGroup.mk' K
  have hn : f w ≠ 0 := by
    intro e
    obtain ⟨a,ha,et⟩ := (QuotientAddGroup.eq_zero_iff (N := K) w).mp e
    exact bad a ha et
  have hne : addOrderOf (f w) ≠ 1 := by
    intro h
    have hh := addOrderOf_nsmul_eq_zero (f w)
    rw [h,one_nsmul] at hh
    exact hn hh
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
  apply independent r hp s u off
  intro i
  let m := orderOf (s i (u i))
  apply hd.trans
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul]
  apply (QuotientAddGroup.eq_zero_iff (N := K) (m • w)).mpr
  refine ⟨m • u i,?_,by rw [t.map_nsmul_eq_pow,t.map_nsmul_eq_pow,ht]⟩
  intro j
  rw [AddChar.map_nsmul_eq_pow]
  by_cases he : j = i
  · subst j; exact pow_orderOf_eq_one _
  rw [off j i he,one_pow]

assert_kernel_only conflict

end Spectral

end Law

end
end TetraStereo.Four
