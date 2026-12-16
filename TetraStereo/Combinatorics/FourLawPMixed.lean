import TetraStereo.Combinatorics.FourLawPAsym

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

theorem five_phase [IsAddCyclic G] {a b : ℕ} (card : Fintype.card G = 2^a*q^b)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hx : Rational x) (hy : Rational y) (eq : Deck 5 x y) :
    ∃ a : G, ∀ s : AddChar G ℂ, ∀ i, coeff y s i = s a * coeff x s i := by
  classical
  have ok : ¬3 ∣ Fintype.card G := by
    rw [card,← (by decide : Nat.Prime 3).coprime_iff_not_dvd]
    exact Nat.coprime_mul_iff_right.mpr ⟨(by decide : Nat.Coprime 3 2).pow_right a,
      ((Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (by omega)).pow_right b⟩
  let J := {t : AddChar G ℂ × I // coeff x t.1 t.2 ≠ 0}
  let S := fun j : J => j.val.1
  let b := fun j : J => j.val.2
  let c := fun j : J => ratio x y (S j) (b j)
  have all : ∃ a : G, ∀ j : J, S j a = c j := by
    by_contra! bad
    choose j hj using bad
    have pairs (u v : J) : ∃ a : G, S u a = c u ∧ S v a = c v :=
      five_pair card hq (by omega) hx eq ok _ _ _ _ u.property v.property
    obtain ⟨a,ha⟩ := helly additive_cyclic S c (two_eqns S c pairs) (univ.image j)
    exact hj a (ha _ (mem_image_of_mem _ (mem_univ _)))
  obtain ⟨a,ha⟩ := all
  refine ⟨a,fun s i => ?_⟩
  by_cases hn : coeff x s i ≠ 0
  · have e : s a = coeff y s i / coeff x s i := ha ⟨(s,i),hn⟩
    rw [e,div_mul_cancel₀ _ hn]
  have e := eq.relation [(s,i),(-s,i)] (by simp) (by simp [modes])
  rw [not_ne_iff] at hn
  simp [spectrum,hn] at e
  rw [hn,mul_zero]
  by_contra z
  exact hy.neg _ _ z (e.resolve_left z)

/-- Five triple channels cost 15 positions, rounded to even parity order 16. -/
theorem prime_mixed (p : ℕ) [Fact p.Prime] (hp : Odd p) {a b : ℕ}
    (shape : p-1 = 2^a*q^b) (hq : q.Prime) (hq5 : 5 ≤ q) : orderAt p ≤ 16 := by
  have f : StepBound p 3 5 := by
    intro u v eq
    have size : Fintype.card (Steps p) = 2^a*q^b := by
      unfold Steps
      rw [Fintype.card_additive,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime),shape]
    obtain ⟨a,h⟩ := five_phase size hq hq5 (light_rat 3 v) (light_rat 3 u) eq
    exact translate (AddChar.doubleDualEmb a) h
  exact odd_compose (prime_inner p) f hp (by decide) (by decide) (by decide)

assert_kernel_only prime_mixed

end Spectral

end Law

end
end TetraStereo.Four
