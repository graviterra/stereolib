import TetraStereo.Combinatorics.FourLawPChain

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

/- One odd-order equation can be kept while correcting the other sign. -/
omit [Fintype G] in
theorem lift_sign {m : ℕ} (hm : Odd m) (s t : AddChar G ℂ)
    (hs : m • s = 0) (a v w : G) (sv : s a ^ 2 = s v ^ 2) (tw : t a ^ 2 = t w ^ 2) :
    ∃ z : G, s z = s v ∧ t z = t w := by
  have kill (u : G) : s u ^ m = 1 := congrArg (fun c : AddChar G ℂ => c u) hs
  have shift (c : AddChar G ℂ) (u : G) (h : c a ^ 2 = c u ^ 2) :
      c a ^ (m+1) = c u ^ (m+1) := by
    obtain ⟨r,hr⟩ := hm
    rw [show m+1=2*(r+1) by omega,pow_mul,pow_mul,h]
  refine ⟨(m+1) • a - m • w,?_,?_⟩
  · rw [s.map_sub_eq_div,s.map_nsmul_eq_pow,s.map_nsmul_eq_pow,shift s v sv,pow_succ,
      kill,kill,one_mul,div_one]
  rw [t.map_sub_eq_div,t.map_nsmul_eq_pow,t.map_nsmul_eq_pow,shift t w tw,pow_succ,
    mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ (clean _ _))]

theorem exact_pair [IsAddCyclic G] {m : ℕ} (card : Fintype.card G = 2*q^m)
    (hq : q.Prime) (hm : Odd (q^m)) (hx : Rational x) (eq : Deck 4 x y)
    (ok : ¬3 ∣ Fintype.card G) (s t : AddChar G ℂ) (i j : I) (hs : coeff x s i ≠ 0)
    (ht : coeff x t j ≠ 0) : ∃ a : G, s a = ratio x y s i ∧ t a = ratio x y t j := by
  obtain ⟨a,ha,ha'⟩ := doubled_pair hx eq ok s t i j hs ht
  obtain ⟨v,hv⟩ := one_solution hx eq ok s i hs
  obtain ⟨w,hw⟩ := one_solution hx eq ok t j ht
  by_cases h : q^m • s = 0
  · rw [← hv,← hw]
    exact lift_sign hm s t h a v w (by rwa [hv]) (by rwa [hw])
  by_cases g : q^m • t = 0
  · rw [← hv,← hw]
    obtain ⟨z,u,u'⟩ := lift_sign hm t s g a w v (by rwa [hw]) (by rwa [hv])
    exact ⟨z,u',u⟩
  rcases comparable card hq s t h g with d|d
  · exact dependent_pair hx eq ok s t i j hs ht d
  obtain ⟨z,u,u'⟩ := dependent_pair hx eq ok t s j i ht hs d
  exact ⟨z,u',u⟩

assert_kernel_only exact_pair

end Spectral

end Law

end
end TetraStereo.Four
