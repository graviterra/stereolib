import TetraStereo.Combinatorics.FourLawQPrimeOrbit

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

def Flat (x : ZMod p → Bool) := ∀ d : Dir p,
  read [0,1] d x = read [0,1] 1 x

theorem flat_missing (hp : 5 ≤ p)
    (flat : ∀ d : Dir p, read [0,1] d x = read [0,1] 1 x) :
    ¬ Selectable x := by
  have prime := (Fact.out : p.Prime)
  have eq (d : Dir p) (j : ZMod p) : read [0,j] d x = read [0,j] 1 x := by
    by_cases h : j = 0
    · subst j
      rw [← signed_read,← signed_read,rescale x 0 d,rescale x 0 1,zero_mul,zero_mul]
    let u := Units.mk0 j h
    have g (a : Dir p) : read [0,j] a x = read [0,1] (u*a) x := by
      rw [change_step,one_mul];rfl
    rw [g,g 1,flat,flat (u*1)]
  rintro ⟨c,b,a,d,sel⟩
  have e (i : Dir p) : selector c b i x = selector c b 1 x := by
    unfold selector
    simp_rw [eq i]
  have t : (univ : Finset (Dir p)) ⊆ {a,d} := by
    intro i _
    by_contra bad
    have h := (e i).trans (e a).symm
    simp only [mem_insert,mem_singleton,not_or] at bad
    simp [sel.2,sel.1,bad.1,bad.2] at h
  have le := card_le_card t
  rw [card_univ,ZMod.card_units_eq_totient,Nat.totient_prime prime,card_pair sel.1] at le
  omega

theorem flat_of_missing (hp : Odd p) (hq : ((p-1)/2).Prime) (bad : ¬ Selectable x) :
    Flat x := by
  have hn : 3 ≤ p := by have := hq.two_le;omega
  obtain ⟨s,hs,se,hz⟩ := (prime_failure hn x).mp bad
  have z (t : AddChar (Steps p) ℂ) (ht : t ≠ 0) : coeff (profile x) t 1 = 0 := by
    by_cases e : t (Select.rev p) = 1
    · obtain ⟨j,hj,h⟩ := same_orbit hp hq t s ht hs e se
      have rat : Rational (profile x) := fun d i => trans_rat _ _
      by_contra nz
      have v := rat.unit t 1 hj nz
      rw [h] at v
      exact v hz
    have f (a : Steps p) : profile x (Select.rev p+a) 1 = profile x a 1 := by
      have g : (Select.rev p+a).toMul = -a.toMul := neg_one_mul _
      simp only [profile,g,reflect_pair]
    have v := coeff_translate (profile x) t 1 (Select.rev p)
    simp_rw [f] at v
    by_contra nz
    apply e
    have ht' : t (-(Select.rev p)) = 1 :=
      mul_right_cancel₀ nz (v.symm.trans (one_mul _).symm)
    rw [← one_mul (t _),← ht',← t.map_add_eq_mul,neg_add_cancel,t.map_zero_eq_one,ht']
  intro d
  have g (a : Steps p) : Fintype.card (Steps p) * profile x a 1 = coeff (profile x) 0 1 := by
    rw [← inversion, sum_eq_single 0]
    · simp
    · intro t _ ht;rw [z t ht,mul_zero]
    simp
  exact Complex.ofReal_injective (mul_left_cancel₀
    (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (Steps p) : ℂ) ≠ 0)
    ((g (Additive.ofMul d)).trans (g 0).symm))

theorem safe_failure (hp : Odd p) (hq : ((p-1)/2).Prime) :
    ¬ Selectable x ↔ Flat x :=
  ⟨flat_of_missing hp hq,fun f => flat_missing (by have := hq.two_le;omega) f⟩

assert_kernel_only safe_failure

end Fold
end Spectral

end Law

end
end TetraStereo.Four
