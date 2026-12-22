import TetraStereo.Combinatorics.FourLawSZRegistration
import TetraStereo.Combinatorics.FourLawSZReducePrime

namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Midpoint Reduction Finset Select Binary
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool} {u : ZMod p} {g : Steps p}
  {q a b : ℕ}

theorem card_step : Fintype.card (Steps p) = p-1 := by
  unfold Steps
  rw [Fintype.card_additive,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime)]

theorem expressed (hg : Generated g) (s : AddChar (Steps p) ℂ) :
    ∃ i, mode p i = s := by
  have d : orderOf (s g) ∣ orderOf (mode p 1 g) := by
    rw [mode_order g hg,Nat.gcd_one_right,Nat.div_one,← card_step (p:=p),
      orderOf_dvd_iff_pow_eq_one,← s.map_nsmul_eq_pow,card_nsmul_eq_zero]
    simp
  obtain ⟨i,h⟩ := Binary.multiple hg d
  refine ⟨i,?_⟩
  rw [mode,one_smul] at h
  exact h

theorem effective_period (hp : Odd p) (hg : Generated g) (nu : u ≠ 0)
    (ho : Odd (orderOf u)) (sz : p-1 = 2*orderOf u*b) (sym : dilate u (ones v) = ones v)
    (n : ℕ) (hn : Orders (profile v) g n) : n ∣ b := by
  obtain ⟨s,j,live,rfl⟩ := hn
  obtain ⟨i,rfl⟩ := expressed hg s
  let d := Units.mk0 u nu
  have fixed : step 0 d.val v = v := by
    funext x
    have h : u*x ∈ ones v ↔ x ∈ ones v := by
      conv_lhs => rw [← sym]
      rw [dilate,mem_image]
      refine ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
      rintro ⟨y,hy,e⟩
      rwa [← mul_left_cancel₀ nu e]
    simp only [ones,mem_filter,mem_univ,true_and] at h
    change v (0+x*u) = v x
    rw [zero_add,mul_comm]
    exact Bool.eq_iff_iff.mpr h

  have same (t : Steps p) : profile v (Additive.ofMul d+t) j = profile v t j := by
    rw [add_comm]
    have e : profile (step 0 d.val v) t j = profile v (t+Additive.ofMul d) j :=
      congrArg Complex.ofReal (shifted (t.toMul,false,[0,j]) v 0 d false)
    rw [fixed] at e
    exact e.symm
  have e := coeff_translate (profile v) (mode p i) j (Additive.ofMul d)
  simp only [same] at e
  have h : mode p i (-(Additive.ofMul d)) = 1 :=
    mul_right_cancel₀ live (e.symm.trans (one_mul _).symm)
  have hu : mode p i (Additive.ofMul d) = 1 := by
    have z := (mode p i).map_add_eq_mul (-(Additive.ofMul d)) (Additive.ofMul d)
    rw [neg_add_cancel,AddChar.map_zero_eq_one,h,one_mul] at z
    exact z.symm
  have hi : orderOf u ∣ i := orderOf_dvd_iff_pow_eq_one.mpr (by
    have eq := congrArg Units.val ((mode_trivial _ i).mp hu)
    rw [Units.val_pow_eq_pow_val,Units.val_one] at eq
    exact eq)
  have he : Even i := by
    rcases Nat.even_or_odd i with o|o
    · exact o
    have bad := (even_profile _ _ live).symm.trans (mode_odd hp o)
    norm_num at bad
  obtain ⟨r,hr⟩ := shift_odd_div ho hi he
  rw [orderOf_dvd_iff_pow_eq_one,mode,AddChar.nsmul_apply,← pow_mul]
  have e' : i*b = r*Fintype.card (Steps p) := by rw [card_step,sz,hr];ring
  rw [e',mul_comm,pow_mul,← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero,
    AddChar.map_zero_eq_one,one_pow]

theorem effective_alignment (hp : Odd p) (nu : u ≠ 0) (ho : Odd (orderOf u))
    (prime : q.Prime) (oq : Odd q) (sz : p-1 = 2*orderOf u*q^a)
    (sym : dilate u (ones v) = ones v) (tie : Tie6 v w) :
    ∃ d, profile w = fun t => profile v (d+t) := by
  obtain ⟨g,hg⟩ := Binary.generator (G := Steps p)
  have div := effective_period hp hg nu ho sz sym
  exact Binary.align hg (profile_rat v) (profile_rat w) (profile_deck tie)
    (fun n hn => Odd.of_dvd_nat oq.pow (div n hn)) (Binary.prime_power prime div)

assert_kernel_only effective_alignment
#print axioms effective_alignment
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
