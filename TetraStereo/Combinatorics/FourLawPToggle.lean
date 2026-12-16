import TetraStereo.Combinatorics.FourLawPPull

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

/-- Either the two characters are nested or a shift toggles one
character while fixing the other. This compares their 2-parts. -/
theorem toggle [IsAddCyclic G] {a b : ℕ} (card : Fintype.card G = 2^a*q^b)
    (hq : q.Prime) (h2 : 2 < q) (s t : AddChar G ℂ) :
    (∃ j : ℕ, j • s = t) ∨ (∃ j : ℕ, j • t = s) ∨
    (∃ w, s w = 1 ∧ t w = -1) ∨ (∃ w, t w = 1 ∧ s w = -1) := by
  let e := zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic G)
  haveI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let g := e 1
  have hg (a : G) : ∃ j : ℕ, j • g = a := by
    refine ⟨(e.symm a).val,?_⟩
    unfold g
    rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val,e.apply_symm_apply]
  have shape (u : AddChar G ℂ) : ∃ i j : ℕ, j ≤ b ∧ orderOf (u g) = 2^i*q^j := by
    have d : orderOf (u g) ∣ 2^a*q^b := by
      rw [← card,orderOf_dvd_iff_pow_eq_one,← u.map_nsmul_eq_pow,card_nsmul_eq_zero]
      simp
    obtain ⟨r,v,hr,hv,e⟩ := Nat.dvd_mul.mp d
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hr
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
    exact ⟨i,j,hj,e.symm⟩
  have dep (u v : AddChar G ℂ) (d : orderOf (v g) ∣ orderOf (u g)) :
      ∃ j : ℕ, j • u = v := by
    haveI : NeZero (orderOf (u g)) := ⟨(root_order u g).ne'⟩
    have h : IsPrimitiveRoot (u g) (orderOf (u g)) := IsPrimitiveRoot.iff_orderOf.mpr rfl
    obtain ⟨j,_,hj⟩ := h.eq_pow_of_pow_eq_one (orderOf_dvd_iff_pow_eq_one.mp d)
    refine ⟨j,?_⟩
    ext a
    obtain ⟨b,rfl⟩ := hg a
    rw [AddChar.nsmul_apply,AddChar.map_nsmul_eq_pow,AddChar.map_nsmul_eq_pow,pow_right_comm,hj]
  have flip (u v : AddChar G ℂ) {i j r l : ℕ} (hj : j ≤ b) (hl : l ≤ b)
      (hu : orderOf (u g) = 2^i*q^j) (hv : orderOf (v g) = 2^r*q^l) (h : i < r) :
      ∃ w, u w = 1 ∧ v w = -1 := by
    let m := 2^(r-1)*q^b
    refine ⟨m • g,?_,?_⟩
    · rw [u.map_nsmul_eq_pow,← orderOf_dvd_iff_pow_eq_one,hu]
      exact Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ hj)
    have sq : v (m • g) ^ 2 = (1 : ℂ)^2 := by
      rw [one_pow,v.map_nsmul_eq_pow,← pow_mul,← orderOf_dvd_iff_pow_eq_one,hv]
      have me : m*2 = 2^r*q^b := by
        unfold m
        rw [mul_right_comm,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
      rw [me]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hl)
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_left ?_
    rw [v.map_nsmul_eq_pow,← orderOf_dvd_iff_pow_eq_one,hv]
    intro dvd
    have co := ((Nat.coprime_primes Nat.prime_two hq).mpr h2.ne).pow r b
    have d : 2^r ∣ (2:ℕ)^(r-1) :=
      co.dvd_of_dvd_mul_right ((dvd_mul_right _ (q^l)).trans dvd)
    exact (not_le_of_gt (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) (by omega : r-1 < r)))
      (Nat.le_of_dvd (by positivity) d)
  obtain ⟨i,j,hj,hs⟩ := shape s
  obtain ⟨r,l,hl,ht⟩ := shape t
  rcases lt_trichotomy i r with h|h|h
  · exact .inr (.inr (.inl (flip s t hj hl hs ht h)))
  · subst r
    rcases le_total l j with e|e
    · exact .inl (dep s t (by rw [hs,ht];exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ e)))
    exact .inr (.inl (dep t s (by rw [hs,ht];exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ e))))
  exact .inr (.inr (.inr (flip t s hl hj ht hs h)))

assert_kernel_only toggle

end Spectral

end Law

end
end TetraStereo.Four
