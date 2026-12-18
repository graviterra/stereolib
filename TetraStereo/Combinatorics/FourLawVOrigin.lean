import TetraStereo.Combinatorics.FourLawVBinary

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Closing
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {u : (ZMod p)ˣ}

theorem identify (t : Tie6 x y) (hx : Fixed x u) (hy : Fixed y u) (cl : Closes u) :
    x ∈ views y := by
  obtain ⟨a,ha⟩ := reconstruct (prime_steps p) (by decide) (rational y) (rational x)
    (fun L h => (binary t hx hy cl L h).symm)
  have test (i : ZMod p) : (x i = x 0 ↔ y (i * a.toMul.val) = y 0) := by
    by_cases z : i = 0
    · simp [z]
    have h := congrFun (congrFun ha (Additive.ofMul (Units.mk0 i z))) ()
    change (if x i = x 0 then (0 : ℂ) else 1) =
      (if y (a.toMul.val * i) = y 0 then 0 else 1) at h
    rw [mul_comm] at h
    split_ifs at h <;> simp [*] at *
  refine has_view.mpr ⟨0,a.toMul,?_⟩
  by_cases c : x 0 = y 0
  · left
    funext i
    simp only [step,zero_add]
    have e := test i
    rw [c] at e
    revert e
    cases x i <;> cases y (i*a.toMul.val) <;> cases y 0 <;> decide
  right
  funext i
  simp only [flip,step,zero_add]
  have e := test i
  revert c e
  cases x i <;> cases y (i*a.toMul.val) <;> cases x 0 <;> cases y 0 <;> decide

theorem transfer (t : Tie6 x y) (hx : Fixed x u) :
    (fun d => light 3 y (Additive.ofMul u+d)) = light 3 y := by
  let a := Additive.ofMul u
  have ex (d : Steps p) : step 0 (a+d).toMul x = step 0 d.toMul x := by
    funext i
    change x (0 + i*(u.val*d.toMul.val)) = x (0+i*d.toMul.val)
    rw [zero_add,zero_add,mul_comm u.val,← mul_assoc,hx]
  have g : (fun d => light 3 x (a+d)) = light 3 x := by
    funext d i
    change (trans i.val (step 0 (a+d).toMul x) : ℂ) = trans i.val (step 0 d.toMul x)
    rw [ex]
  apply separate
  intro s i
  have e := congrArg (fun f => coeff f s i) g
  change (∑ d, s d * light 3 x (a+d) i) = coeff (light 3 x) s i at e
  change (∑ d, s d * light 3 y (a+d) i) = coeff (light 3 y) s i
  rw [coeff_translate] at e ⊢
  by_cases zero : coeff (light 3 x) s i = 0
  · rw [(shared t s i).mp zero,mul_zero]
  rw [show s (-a) = 1 from mul_right_cancel₀ zero (e.trans (one_mul _).symm),one_mul]

assert_kernel_only identify
assert_kernel_only transfer

end Closing
end Spectral

end Law

end
end TetraStereo.Four
