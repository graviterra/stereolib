import TetraStereo.Combinatorics.FourLawPShort

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]

theorem inner_four (shape : Odd n ∨ ∃ m : ℕ, n = 2^m) : TranslationBound n 4 := by
  intro x y h
  have eq : Deck 4 (signs y) (signs x) := by
    intro L hl
    change ∑ a, shiftedProd (signs y) L a = ∑ a, shiftedProd (signs x) L a
    rw [signs_sum,signs_sum,h _ (by rwa [List.length_map])]
  obtain ⟨a,ha⟩ := order_four (by rwa [ZMod.card]) (signs_rat y) (signs_rat x) eq
  refine ⟨a,?_⟩
  funext j
  apply signs_inj
  have e := congrFun (congrFun ha j) ()
  simpa only [signs,step,Units.val_one,mul_one] using e

theorem odd_rank (hn : Odd n) : RankLe (Steps n) n.primeFactors.card := by
  intro p hp
  have t := unit_torsion n (NeZero.ne n) hp
  have h : ¬2 ∣ n := by obtain ⟨m,hm⟩ := hn;omega
  rw [cost,if_neg h,add_zero] at t
  exact t

theorem prime_count (hn : 1 < n) : 0 < n.primeFactors.card := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  exact card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,NeZero.ne n⟩⟩

/-- For odd lengths the two reductions together improve 18(ω+3)
to 12(ω+1). -/
theorem odd_bound (h : Odd n) (hn : 1 < n) :
    orderAt n ≤ 12*(n.primeFactors.card+1) :=
  odd_compose (inner_four (.inl h)) (step_of_rank (odd_rank h) (prime_count hn) 4)
    h (Even.mul_right (by decide : Even 12) _) (by omega) (by omega)

theorem prime_twopow (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (pow : ∃ m : ℕ, p-1 = 2^m) : orderAt p ≤ 12 := by
  have f : StepBound p 3 4 := by
    intro x y eq
    have size : Fintype.card (Steps p) = p-1 := by
      unfold Steps
      rw [Fintype.card_additive,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime)]
    exact order_four (.inr (by rwa [size])) (light_rat 3 y) (light_rat 3 x) eq
  exact odd_compose (prime_inner p) f hp (by decide) (by decide) (by decide)

/-- Uniform bound for binary-power lengths, including the color swap. -/
theorem binary_bound (m : ℕ) : orderAt (2^(m+1)) ≤ 32 := by
  let n := 2^(m+1)
  have card : Fintype.card (Frame n) = 2^(m+1) := by
    unfold Frame
    rw [Fintype.card_prod,Fintype.card_additive,ZMod.card_units_eq_totient,ZMod.card]
    unfold n
    rw [Nat.totient_prime_pow_succ Nat.prime_two,show 2-1 = (1:ℕ) by rfl,mul_one,pow_succ]
  have r : RankLe (Frame n) 3 := by
    have t := frame_rank n
    have c : n.primeFactors.card = 1 := by simp [n,Nat.primeFactors_pow_succ,Nat.prime_two.primeFactors]
    rw [c] at t
    exact t
  have f : QuotientBound n 4 8 := by
    intro x y h
    have eq : Deck 8 (channels 4 y) (channels 4 x) := by
      intro L hl
      change ∑ g, shiftedProd (channels 4 y) L g = ∑ g, shiftedProd (channels 4 x) L g
      rw [channel_sum,channel_sum,h (L.map request) (by rwa [List.length_map]) ?_]
      intro t ht
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      exact j.2.property
    obtain ⟨g,hg⟩ := short_reconstruct r
      (binary_quadratic (channels_rat 4 y) eq (by decide) card) (channels_rat 4 x) eq
    refine ⟨g.1.toMul,bit g.2,?_⟩
    intro L hL
    have e := congrFun (congrFun hg 0) (⟨L,hL⟩ : Channel n 4)
    rw [add_zero] at e
    change (trans L (step 0 1 x) : ℂ) = (feature y g.1.toMul (bit g.2) L : ℂ) at e
    rw [roll] at e
    exact Complex.ofReal_injective e
  exact compose_bounds (inner_four (.inr ⟨m+1,rfl⟩)) f

assert_kernel_only odd_bound
assert_kernel_only prime_twopow
assert_kernel_only binary_bound

end Spectral

end Law

end
end TetraStereo.Four
