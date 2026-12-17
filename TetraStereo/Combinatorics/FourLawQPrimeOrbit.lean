import TetraStereo.Combinatorics.FourLawQCompose

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Fold
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {k : ℕ}

theorem generate {G : Type} [AddCommGroup G] [Fintype G] (hq : (Fintype.card G).Prime)
    (s t : AddChar G ℂ) (hs : s ≠ 0) (ht : t ≠ 0) :
    ∃ j : ℕ, j.Coprime (Fintype.card G) ∧ j • s = t := by
  haveI : Fact (Fintype.card G).Prime := ⟨hq⟩
  have size : Nat.card (AddChar G ℂ) = Fintype.card G := by
    rw [Nat.card_eq_fintype_card,AddChar.card_eq]
  obtain ⟨j,e⟩ : ∃ j : ℕ, j • s = t :=
    mem_multiples_of_prime_card (g' := t) size hs
  refine ⟨j,?_,e⟩
  rw [Nat.coprime_comm,hq.coprime_iff_not_dvd]
  rintro ⟨k,rfl⟩
  rw [mul_comm,mul_smul,killed,nsmul_zero] at e
  exact ht e.symm

theorem goes_down (s : AddChar (Steps p) ℂ) (e : s (Select.rev p) = 1) :
    ∃ r : AddChar (Half p) ℂ, ∀ a, r (proj p a) = s a := by
  let r := fun a => s (chooseDir p a)
  have rr (i) : r (proj p i) = s i := by
    unfold r
    rcases (fibers _ _).mp (right_inv (proj p i)) with h|h
    · rw [Additive.toMul.injective h]
    have g : chooseDir p (proj p i) = Select.rev p + i := by
      apply Additive.toMul.injective
      change _ = (-1:Dir p)*i.toMul
      rw [neg_one_mul,h]
    rw [g,s.map_add_eq_mul,e,one_mul]
  refine ⟨⟨r,?_,?_⟩,rr⟩
  · rw [← map_zero (proj p),rr,s.map_zero_eq_one]
  intro i j
  obtain ⟨a,rfl⟩ := onto p i
  obtain ⟨b,rfl⟩ := onto p j
  rw [← map_add,rr,rr,rr,s.map_add_eq_mul]

theorem same_orbit (hp : Odd p) (hq : ((p-1)/2).Prime) (s t : AddChar (Steps p) ℂ)
    (hs : s ≠ 0) (ht : t ≠ 0) (se : s (Select.rev p) = 1) (te : t (Select.rev p) = 1) :
    ∃ j : ℕ, j.Coprime (Fintype.card (Steps p)) ∧ j • s = t := by
  obtain ⟨u,hu⟩ := goes_down s se
  obtain ⟨v,hv⟩ := goes_down t te
  obtain ⟨j,co,e⟩ := generate (G := Half p) (by rwa [size hp]) u v
    (by rintro rfl;exact hs (by ext i;exact (hu i).symm))
    (by rintro rfl;exact ht (by ext i;exact (hv i).symm))
  have card : Fintype.card (Steps p) = 2*Fintype.card (Half p) := by
    rw [size hp]
    unfold Steps
    rw [Fintype.card_additive,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime)]
    obtain ⟨k,hk⟩ := hp;omega
  let b := Fintype.card (Half p)
  obtain ⟨w,c,d⟩ : ∃ w : ℕ, w.Coprime (2*b) ∧ w • u = v := by
    by_cases even : 2 ∣ j
    · have odd : ¬ 2 ∣ b := fun h => Nat.prime_two.not_dvd_one (by rw [← co];exact Nat.dvd_gcd even h)
      refine ⟨j+b,Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩,?_⟩
      · rw [Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd];omega
      · simpa [Nat.coprime_add_self_left] using co
      rw [add_smul,killed,add_zero,e]
    exact ⟨j,Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr even).symm,co⟩,e⟩
  refine ⟨w,by rwa [card],?_⟩
  ext a
  rw [AddChar.nsmul_apply,← hu a,← hv a,← AddChar.nsmul_apply,d]

assert_kernel_only same_orbit

end Fold
end Spectral

end Law

end
end TetraStereo.Four
