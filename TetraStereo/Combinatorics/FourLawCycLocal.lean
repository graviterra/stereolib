import TetraStereo.Combinatorics.FourLawRUCancelWide
import TetraStereo.Combinatorics.FourLawSixGrid

/-! Midpoint interpolation on one prime-power coordinate. -/

namespace TetraStereo.Four.Law.Spectral.Binary.Cyclic
noncomputable section
set_option maxHeartbeats 1400000

/-- The part of Galois equivariance needed for gluing only concerns ratios
which are already roots of unity. -/
structure Phases (n : ℕ) (F : ℕ → ℂ) : Prop where
  periodic : ∀ {u v : ℕ}, u ≡ v [MOD n] → F u = F v
  live : ∀ {u : ℕ}, u.Coprime n → F u ≠ 0
  midpoint : ∀ {u v w : ℕ}, u.Coprime n → v.Coprime n → w.Coprime n →
    u + w ≡ v + v [MOD n] → F u * F w = F v ^ 2
  change : ∀ {u v : ℕ} {r : ℂ}, u.Coprime n → v.Coprime n → r ^ n = 1 →
    F u = r * F 1 → F (u*v) = r ^ v * F v

variable {n p b : ℕ} {F : ℕ → ℂ}

private theorem jump (hp : 5 ≤ p) (j : ℕ) (hj : 2 ≤ j) :
    ∃ u v : ℕ, u < j ∧ v < j ∧ u+j = v+v ∧ ¬p ∣ (1+u) ∧ ¬p ∣ (1+v) := by
  by_cases h : p ∣ (1+(j-1))
  · have big := Nat.le_of_dvd (by omega) h
    refine ⟨j-4,j-2,by omega,by omega,by omega,?_,?_⟩
    · intro d
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub h d)
      omega
    intro d
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub h d)
    omega
  by_cases k : p ∣ (1+(j-2))
  · have big := Nat.le_of_dvd (by omega) k
    refine ⟨j-6,j-3,by omega,by omega,by omega,?_,?_⟩
    · intro d
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub k d)
      omega
    intro d
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub k d)
    omega
  exact ⟨j-2,j-1,by omega,by omega,by omega,k,h⟩

private theorem progression (h : Phases n F)
    (prev : ∀ j : ℕ, 2 ≤ j → ∃ u v : ℕ, u < j ∧ v < j ∧ u+j = v+v ∧
      (1+b*u).Coprime n ∧ (1+b*v).Coprime n)
    (j : ℕ) (hj : (1+b*j).Coprime n) :
    F (1+b*j) = (F (1+b)/F 1)^j * F 1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have ne := h.live (Nat.coprime_one_left n)
    by_cases e : j = 0
    · simp [e]
    by_cases e' : j = 1
    · simp only [e',mul_one,pow_one,div_mul_cancel₀ _ ne]
    obtain ⟨u,v,hu,hv,mid,cu,cv⟩ := prev j (by omega)
    apply mul_left_cancel₀ (h.live cu)
    have m := h.midpoint cu cv hj (by
      rw [show 1+b*u+(1+b*j)=1+b*v+(1+b*v) by
        linear_combination b * mid])
    rw [m,ih u hu cu,ih v hv cv,mul_mul_mul_comm,← pow_add,mid,pow_add]
    ring

private theorem wrap (h : Phases n F) (hn : 0 < n) (db : b ∣ n) (ds : b ∣ 6)
    (prev : ∀ j : ℕ, 2 ≤ j → ∃ u v : ℕ, u < j ∧ v < j ∧ u+j = v+v ∧
      (1+b*u).Coprime n ∧ (1+b*v).Coprime n) :
    ∃ c : ℂ, c^n = 1 ∧ ∀ j : ℕ, (1+6*j).Coprime n → F (1+6*j) = c^(6*j) * F 1 := by
  obtain ⟨d,hd⟩ := db
  haveI : NeZero d := ⟨by intro z; rw [z,mul_zero] at hd; omega⟩
  have back : 1+b*d ≡ 1 [MOD n] := by simp [← hd,Nat.ModEq]
  have atd := progression h prev d (show (1+b*d).Coprime n from
    back.gcd_eq.trans (Nat.coprime_one_left n))
  rw [h.periodic back] at atd
  have root : (F (1+b)/F 1)^d = 1 := by
    apply mul_right_cancel₀ (h.live (Nat.coprime_one_left n))
    rw [one_mul,← atd]
  obtain ⟨ζ,hζ⟩ : ∃ z : ℂ, IsPrimitiveRoot z n :=
    ⟨_,Complex.isPrimitiveRoot_exp n hn.ne'⟩
  obtain ⟨k,_,hk⟩ := (hζ.pow hn hd).eq_pow_of_pow_eq_one root
  refine ⟨ζ^k,by rw [pow_right_comm,hζ.pow_eq_one,one_pow],fun j hj => ?_⟩
  obtain ⟨l,hl⟩ := dvd_mul_of_dvd_left ds j
  rw [hl] at hj ⊢
  rw [progression h prev l hj,pow_mul (ζ^k),pow_right_comm ζ k,hk]

theorem prime_power (h : Phases n F) {k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (e : n = p^k) :
    ∃ c : ℂ, c^n = 1 ∧ ∀ j : ℕ, (1+6*j).Coprime n → F (1+6*j) = c^(6*j) * F 1 := by
  subst n
  have hn := pow_pos hp.pos k
  by_cases small : p ∣ 6
  · have co (j : ℕ) : (1+p*j).Coprime (p^k) := by
      apply hp.coprime_pow_of_not_dvd
      rw [add_comm,Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
      exact fun d => hp.ne_one (Nat.eq_one_of_dvd_one d)
    exact wrap h hn (dvd_pow_self _ hk.ne') small
      (fun j hj => ⟨j-2,j-1,by omega,by omega,by omega,co _,co _⟩)
  have big : 5 ≤ p := by
    have := hp.two_le
    have np : p ≠ 4 := by intro z; rw [z] at hp; revert hp; decide
    have n2 : p ≠ 2 := by intro z; apply small; rw [z]; decide
    have n3 : p ≠ 3 := by intro z; apply small; rw [z]; decide
    omega
  apply wrap h hn (one_dvd _) (one_dvd _)
  intro j hj
  obtain ⟨u,v,hu,hv,mid,cu,cv⟩ := jump big j hj
  simp only [one_mul]
  exact ⟨u,v,hu,hv,mid,hp.coprime_pow_of_not_dvd cu,hp.coprime_pow_of_not_dvd cv⟩

assert_kernel_only prime_power

end
end TetraStereo.Four.Law.Spectral.Binary.Cyclic
