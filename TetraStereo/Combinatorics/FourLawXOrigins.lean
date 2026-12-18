import TetraStereo.Combinatorics.FourLawXIsolate

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

def origin (x : Word p) (a : ZMod p) : Word p := step a 1 x

theorem from_origin (x : Word p) (a : ZMod p) (j : ℕ) :
    marked (origin x a) j = ∑ i ∈ ones x, (i-a)^j := by
  unfold marked
  apply sum_bij' (fun i _ => a+i) (fun i _ => i-a)
  · intro i hi
    simpa [ones,origin,step] using hi
  · intro i hi
    simpa [ones,origin,step] using hi
  · intro i _; ring
  · intro i _; ring
  · intro i _; rw [add_sub_cancel_left]

theorem mean (x : Word p) (a : ZMod p) :
    marked (origin x a) 1 = marked x 1 - (ones x).card*a := by
  rw [from_origin]
  simp only [marked,pow_one,sum_sub_distrib,sum_const,nsmul_eq_mul]

theorem square (x : Word p) (a : ZMod p) :
    marked (origin x a) 2 =
      marked x 2 - 2*a*marked x 1 + (ones x).card*a^2 := by
  have e (i : ZMod p) : (i-a)^2 = i^2 - 2*a*i + a^2 := by ring
  rw [from_origin]
  simp only [e,marked,pow_one,sum_add_distrib,sum_sub_distrib,
    sum_const,nsmul_eq_mul]
  rw [mul_sum]

def badRoots (x : Word p) := univ.filter (fun a => ¬ Good (origin x a))

theorem at_most_three (nz : ((ones x).card : ZMod p) ≠ 0) :
    (badRoots x).card ≤ 3 := by
  let A := univ.filter (fun a => marked (origin x a) 1 = 0)
  let B := univ.filter (fun a => marked (origin x a) 2 = 0)
  have a1 : A.card ≤ 1 := by
    by_contra! hi
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hi
    simp only [A,mem_filter,mem_univ,true_and,mean,sub_eq_zero] at ha hb
    exact ne (mul_left_cancel₀ nz (ha.symm.trans hb))
  have b2 : B.card ≤ 2 := by
    have pair (a b : ZMod p) (ha : a ∈ B) (hb : b ∈ B) (ne : a ≠ b) :
        ((ones x).card : ZMod p) * (a+b) = 2*marked x 1 := by
      simp only [B,mem_filter,mem_univ,true_and,square] at ha hb
      apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
      linear_combination ha - hb
    by_contra! hi
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp hi
    exact bc (add_left_cancel (mul_left_cancel₀ nz
      ((pair a b ha hb ab).trans (pair a c ha hc ac).symm)))
  have sub : badRoots x ⊆ A ∪ B := by
    intro a ha
    simp only [badRoots,mem_filter,mem_univ,true_and,Good] at ha
    simp only [A,B,mem_union,mem_filter,mem_univ,true_and]
    by_contra! h
    exact ha h
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

/-- In particular for every nonconstant word with at least four
marks there is an origin admitting quadratic direction selection. -/
theorem some_origin (lo : 4 ≤ (ones x).card) (hi : (ones x).card < p) :
    ∃ a ∈ ones x, Good (origin x a) := by
  have nz : ((ones x).card : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hi
  by_contra! no
  have sub : ones x ⊆ badRoots x := fun a ha =>
    mem_filter.mpr ⟨mem_univ _,no a ha⟩
  exact (by omega : ¬ (ones x).card ≤ 3) ((card_le_card sub).trans (at_most_three nz))

assert_kernel_only at_most_three
assert_kernel_only some_origin

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
