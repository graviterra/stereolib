import TetraStereo.Combinatorics.FourLawPLift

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

omit [Fintype G] in
theorem two_eqns (s : I → AddChar G ℂ) (c : I → ℂ)
    (pair : ∀ i j, ∃ a : G, s i a = c i ∧ s j a = c j)
    (T : Finset I) (ht : T.card ≤ 1+1) : ∃ a : G, ∀ i ∈ T, s i a = c i := by
  classical
  rcases T.eq_empty_or_nonempty with h|⟨i,hi⟩
  · exact ⟨0,by simp [h]⟩
  have er : (T.erase i).card ≤ 1 := by have := card_erase_add_one hi;omega
  rcases (T.erase i).eq_empty_or_nonempty with h|⟨j,hj⟩
  · obtain ⟨a,ha,_⟩ := pair i i
    refine ⟨a,fun j hj => ?_⟩
    by_cases g : j = i
    · rwa [g]
    exact False.elim (notMem_empty j (h ▸ (mem_erase.mpr ⟨g,hj⟩ : j ∈ T.erase i)))
  obtain ⟨a,ha,hb⟩ := pair i j
  refine ⟨a,fun b hb' => ?_⟩
  by_cases g : b = i
  · rwa [g]
  rwa [card_le_one.mp er b (mem_erase.mpr ⟨g,hb'⟩) j hj]

theorem safe_phase [IsAddCyclic G] {m : ℕ} (card : Fintype.card G = 2*q^m)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hx : Rational x) (hy : Rational y) (eq : Deck 4 x y) :
    ∃ a : G, ∀ s : AddChar G ℂ, ∀ i, coeff y s i = s a * coeff x s i := by
  classical
  have hm : Odd (q^m) := (hq.odd_of_ne_two (by omega)).pow
  have ok : ¬3 ∣ Fintype.card G := by
    rw [card,← (by decide : Nat.Prime 3).coprime_iff_not_dvd]
    exact Nat.coprime_mul_iff_right.mpr ⟨by decide,
      ((Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (by omega)).pow_right m⟩
  let J := {t : AddChar G ℂ × I // coeff x t.1 t.2 ≠ 0}
  let S := fun j : J => j.val.1
  let b := fun j : J => j.val.2
  let c := fun j : J => ratio x y (S j) (b j)
  have all : ∃ a : G, ∀ j : J, S j a = c j := by
    by_contra! bad
    choose j hj using bad
    have pairs (u v : J) : ∃ a : G, S u a = c u ∧ S v a = c v :=
      exact_pair card hq hm hx eq ok _ _ _ _ u.property v.property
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

/-- Includes safe primes p = 2q+1 with q ≥ 5. -/
theorem prime_safe (p : ℕ) [Fact p.Prime] (hp : Odd p) {m : ℕ}
    (shape : p-1 = 2*q^m) (hq : q.Prime) (hq5 : 5 ≤ q) : orderAt p ≤ 12 := by
  have f : StepBound p 3 4 := by
    intro u v eq
    have size : Fintype.card (Steps p) = 2*q^m := by
      unfold Steps
      rw [Fintype.card_additive,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime),shape]
    obtain ⟨a,h⟩ := safe_phase size hq hq5 (light_rat 3 v) (light_rat 3 u) eq
    exact translate (AddChar.doubleDualEmb a) h
  exact odd_compose (prime_inner p) f hp (by decide) (by decide) (by decide)

assert_kernel_only prime_safe

end Spectral

end Law

end
end TetraStereo.Four
