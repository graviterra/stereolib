import TetraStereo.Combinatorics.FourLawQClasses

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

variable {c d : ZMod p}

theorem draw_sample (hq : ((p-1)/2).Prime) (large : 7 ≤ p) (h : AtCenter x c) :
    draw p c (sample x c) = x := by
  have hp := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have scale (j : ℕ) (i : ZMod p) : x (c+i*4^j) = x (c+i) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,← mul_assoc,h,ih]
  funext z
  obtain ⟨i,rfl⟩ : ∃ i, z = c+i := ⟨z-c,by ring⟩
  simp only [draw,sample,add_sub_cancel_left]
  by_cases zero : i = 0
  · simp [zero]
  rw [if_neg zero]
  obtain ⟨j,e⟩ := generate_four hp hq large (Units.mk0 i zero)
  change (4:ZMod p)^j = i ∨ (4:ZMod p)^j = -i at e
  have power : ((4:ZMod p)^j)^((p-1)/2) = 1 := by
    rw [pow_right_comm,fourth large,one_pow]
  rcases e with e|e
  · rw [← e,if_pos power]
    simpa using (scale j 1).symm
  have f : i = -(4:ZMod p)^j := by rw [e,neg_neg]
  obtain ⟨a,b⟩ := neg_class hq large
  have g : i^((p-1)/2) ≠ 1 := by
    rw [f,← neg_one_mul ((4:ZMod p)^j),mul_pow,a,power,mul_one]
    exact b
  rw [if_neg g,f]
  simpa using (scale j (-1)).symm

theorem centers (large : 7 ≤ p) (a : AtCenter x c) (b : AtCenter x d) (ne : c ≠ d) :
    ∀ i j, x i = x j := by
  let t := (d-c)*3
  have nz : t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm ne))
    (by simpa using small_unit 3 (by decide) (by omega : 3<p))
  have period (i : ZMod p) : x (i+t) = x i := by
    obtain ⟨z,rfl⟩ : ∃ z : ZMod p, i = d+z*4 := by
      have four : (4:ZMod p) ≠ 0 := by simpa using small_unit 4 (by decide) (by omega : 4<p)
      exact ⟨(i-d)/4,by rw [div_mul_cancel₀ _ four];ring⟩
    rw [b z,show d+z*4+t = c+(d+z-c)*4 by unfold t;ring,a,add_sub_cancel]
  have repeats (r : ℕ) (i : ZMod p) : x (i+r • t) = x i := by
    induction r with
    | zero => simp
    | succ r ih => rw [succ_nsmul,← add_assoc,period,ih]
  intro i j
  have sz : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨r,hr⟩ : ∃ r : ℕ, r • t = i-j :=
    mem_multiples_of_prime_card (g' := i-j) sz nz
  simpa only [hr,add_sub_cancel] using repeats r j

assert_kernel_only draw_sample
assert_kernel_only centers

end Fold
end Spectral

end Law

end
end TetraStereo.Four
