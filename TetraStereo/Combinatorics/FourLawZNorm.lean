import TetraStereo.Combinatorics.FourLawZFamily

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

open Select Closing Multiplier
variable {p : ℕ} [Fact p.Prime] {x y : ZMod p → Bool} {g : Steps p}
open Multiplier

theorem zero_two (A : R p) : reduce p 2 (2 * A) = 0 := by
  have e : (2:R p)*A = (2:ℤ) • A := by rw [zsmul_eq_mul]; norm_num
  rw [e,map_zsmul]
  apply AddMonoidAlgebra.ext
  intro i
  change (2:ℤ) • (reduce p 2 A i) = (0 : ZMod 2)
  rw [zsmul_eq_mul,show ((2:ℤ) : ZMod 2) = 0 by decide,zero_mul]

theorem parity_lift (hp : Odd p) (A B C D : R p)
    (e : A^2 + C^2 = B^2 + D^2) : ∃ L : R p, D = A+C-B+2*L := by
  let z := D-(A+C-B)
  let l := Units.mk0 (2 : ZMod p) (MirrorBits.nonzero_two hp)
  have div : ∀ i, (2:ℤ) ∣ z i := by
    refine reduced z 1 l (q := 2) (by simp [l]) 0 (by simp) ?_
    rw [move_one,show z*z = 2 * (A*C + B^2 + D^2 - A*B - B*C - D*(A+C-B)) by
      unfold z
      linear_combination e,zero_two]
  choose f hf using div
  have hz : z = 2 * bundle f := by
    rw [show (2:R p) * bundle f = (2:ℤ) • bundle f by rw [zsmul_eq_mul];norm_num]
    apply AddMonoidAlgebra.ext
    intro i
    rw [scale_at,bundle_at,hf]
  exact ⟨bundle f,by rw [← hz];unfold z; ring⟩

/-- Reduction after one exact division by two. -/
theorem crossed (hp : Odd p) (A B C D : R p)
    (e : A^2 + C^2 = B^2 + D^2) : reduce p 2 ((A-B)*(B-C)) = 0 := by
  obtain ⟨L,rfl⟩ := parity_lift hp A B C D e
  have eq : (A-B)*(B-C) = 2 * (L*(A+C-B)+L^2) := by
    apply Multiplier.cancel (q := 2) (by decide)
    rw [zsmul_eq_mul,zsmul_eq_mul]
    push_cast
    linear_combination e
  rw [eq,zero_two]

/-- A sum-of-squares identity along a Frobenius orbit collapses for bits.
There is no restriction on the fourth vector D. -/
theorem binary_norm (hp : Odd p) (u : Dir p) (k : ℕ) (hu : u.val = (2:ZMod p)^k)
    (D : R p) (e : (Multiplier.bits x)^2 + (Multiplier.move u (Multiplier.move u (Multiplier.bits x)))^2 =
         (Multiplier.move u (Multiplier.bits x))^2 + D^2) : Fixed x u := by
  let l := Units.mk0 (2 : ZMod p) (MirrorBits.nonzero_two hp)
  have div := reduced (Multiplier.bits x - Multiplier.move u (Multiplier.bits x)) u l (q := 2) (by simp [l])
    k (by simpa using hu) (by rw [map_sub (Multiplier.move u)]; exact crossed hp _ _ _ _ e)
  intro i
  have a := div (i*u.val)
  change (2:ℤ) ∣ (Multiplier.bits x (i*u.val) - Multiplier.move u (Multiplier.bits x) (i*u.val)) at a
  rw [move_at,mul_assoc,Units.mul_inv,mul_one] at a
  simp only [Multiplier.bits,bundle_at] at a
  cases b : x (i*u.val) <;> cases c : x i <;> simp [b,c] at *

theorem no_alternation (hp : Odd p) (h : Fixed x (-1))
    (u : Dir p) (k : ℕ) (hu : u.val = (2:ZMod p)^k)
    (e : ∀ i, Multiplier.hits x i + Multiplier.hits x (i*(u⁻¹).val^2) =
       Multiplier.hits x (i*(u⁻¹).val) + Multiplier.hits x (i*(u⁻¹).val^3)) : Fixed x u := by
  apply binary_norm hp u k hu (Multiplier.move u (Multiplier.move u (Multiplier.move u (Multiplier.bits x))))
  simp only [← map_pow]
  apply AddMonoidAlgebra.ext
  intro i
  have add (A B : R p) : (A+B) i = A i + B i := rfl
  rw [add,add]
  simp only [move_at,MirrorBits.square h,mul_assoc]
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using e i

assert_kernel_only crossed
assert_kernel_only binary_norm
assert_kernel_only no_alternation
#print axioms no_alternation

end
end TetraStereo.Four.Law.Spectral.Binary
