import TetraStereo.Combinatorics.FourLawZMirror

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

open Select Closing Multiplier
variable {p : ℕ} [Fact p.Prime] {x y : ZMod p → Bool} {g : Steps p}

theorem semiprime {D : ℕ → Prop} {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (div : ∀ n, D n → n ∣ q*r) : Linked D := by
  have either (n : ℕ) (hn : D n) : n = 1 ∨ n = q*r ∨ n.Prime := by
    have d := div n hn
    by_cases h : q ∣ n
    · obtain ⟨j,rfl⟩ := h
      rw [Nat.mul_dvd_mul_iff_left hq.pos] at d
      rcases (Nat.dvd_prime hr).mp d with rfl|rfl
      · exact .inr (.inr (by simpa))
      exact .inr (.inl rfl)
    have a := (hq.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left d
    rcases (Nat.dvd_prime hr).mp a with rfl|rfl
    · exact .inl rfl
    exact .inr (.inr hr)
  apply chain
  intro b c hb hc
  rcases either b hb with rfl|rfl|u
  · exact .inl (one_dvd _)
  · exact .inr (.inl (div _ hc))
  rcases either c hc with rfl|rfl|v
  · exact .inr (.inl (one_dvd _))
  · exact .inl (div _ hb)
  by_cases e : b ∣ c
  · exact .inl e
  exact .inr (.inr (u.coprime_iff_not_dvd.mpr e))

theorem shaped {D : ℕ → Prop} {m : ℕ} (div : ∀ n, D n → n ∣ m)
    (shape : (∃ q a : ℕ, q.Prime ∧ m = q^a) ∨ (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r)) :
    Linked D := by
  rcases shape with ⟨q,a,hq,rfl⟩|⟨q,r,hq,hr,rfl⟩
  · exact prime_power hq div
  exact semiprime hq hr div

/-- The effective period of the pair channel can be much smaller than
the order of the full step group. -/
theorem odd_period {m : ℕ} (hp : Odd p) (h : Around x (-1))
    (hg : Generated g) (hm : Odd m)
    (repeats : ∀ t, profile x (m • g + t) = profile x t)
    (shape : (∃ q a : ℕ, q.Prime ∧ m = q^a) ∨ (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r))
    (y : ZMod p → Bool) : parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y := by
  have div (n) (hn : Orders (profile x) g n) : n ∣ m := by
    obtain ⟨s,i,nz,rfl⟩ := hn
    have a := coeff_translate (profile x) s i (m • g)
    simp only [repeats] at a
    have b : s (-(m • g)) = 1 := mul_right_cancel₀ nz (a.symm.trans (one_mul _).symm)
    rw [orderOf_dvd_iff_pow_eq_one,← s.map_nsmul_eq_pow]
    have e := s.map_add_eq_mul (-(m • g)) (m • g)
    rw [neg_add_cancel,s.map_zero_eq_one,b,one_mul] at e
    exact e.symm
  exact mirror_six hp h hg (fun n hn => Odd.of_dvd_nat hm (div n hn)) (shaped div shape) y

/-- No spectral test or period witness is needed when the number of
directions modulo sign is an odd prime power or a product of two odd primes. -/
theorem mirror_family (hp : Odd p) (ho : Odd ((p-1)/2))
    (shape : (∃ q a : ℕ, q.Prime ∧ (p-1)/2 = q^a) ∨
             (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ (p-1)/2 = q*r))
    (h : Around x (-1)) (y : ZMod p → Bool) :
    parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y := by
  obtain ⟨g,hg⟩ := generator (G := Steps p)
  exact mirror_six hp h hg (fun n hn => Odd.of_dvd_nat ho (pair_period hp n hn))
    (shaped (pair_period hp) shape) y

assert_kernel_only semiprime
assert_kernel_only odd_period
assert_kernel_only mirror_family
#print axioms mirror_family

end
end TetraStereo.Four.Law.Spectral.Binary
