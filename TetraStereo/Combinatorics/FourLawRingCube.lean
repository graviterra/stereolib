import TetraStereo.Combinatorics.FourLawRingAdditive

/-! The product at a third-turn orbit of an additive character
has zero total additive frequency. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold.Rings
open Finset Select Reduction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v : ZMod p → Bool} {g : Steps p}

variable {a b : Steps p}

omit [Fact p.Prime] in
theorem third (h : orderOf a.toMul = 3) : a+(a+a)=0 := by
  have e : (3:ℕ) • a = 0 := Additive.toMul.injective (by
    rw [toMul_nsmul,← h,pow_orderOf_eq_one];rfl)
  rw [show a+(a+a) = (3:ℕ) • a by abel,e]

omit [Fact p.Prime] in
theorem cycle (h : orderOf a.toMul = 3) (d : Steps p) :
    a+(a+(a+d))=d := by
  rw [← add_assoc a a d,← add_assoc, third h,zero_add]

omit [Fact p.Prime] in
theorem root (h : orderOf a.toMul = 3) : IsPrimitiveRoot a.toMul.val 3 :=
  IsPrimitiveRoot.iff_orderOf.mpr (by rw [orderOf_units,h])

theorem phase (v : ZMod p → Bool) (s : Char p) (d a : Steps p) :
    amp v s (a+d) = amp v ((a.toMul⁻¹).val.val • s) d := by
  unfold amp
  refine Fintype.sum_equiv a.toMul.mulRight _ _ fun i => ?_
  change s i * bit v (a+d) i = ((a.toMul⁻¹).val.val • s) (i*a.toMul.val) * _
  rw [AddChar.nsmul_apply,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,
    mul_left_comm,Units.inv_mul,mul_one]
  simp [bit,mul_assoc,show a.toMul.mulRight i = i*a.toMul.val from rfl]

def cube (v : ZMod p → Bool) (s : Char p) (a d : Steps p) :=
  amp v s d * amp v s (a+d) * amp v s (a+(a+d))

theorem cube_only (v : ZMod p → Bool) (s : Char p)
    (h : orderOf a.toMul = 3) : Only v 3 (cube v s a) := by
  let u : ZMod p := (a.toMul⁻¹).val
  have hu : IsPrimitiveRoot u 3 := root (a:=-a) (by
    change orderOf (a.toMul⁻¹) = 3
    rw [orderOf_inv,h])
  have z : 1+u+u*u = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hu.ne_one (by decide)))
    linear_combination hu.pow_eq_one
  have k : s + u.val • s + u.val • u.val • s = 0 := by
    ext x
    simp only [AddChar.add_apply,AddChar.nsmul_apply,← AddChar.map_nsmul_eq_pow,
      ← AddChar.map_add_eq_mul,nsmul_eq_mul,ZMod.natCast_zmod_val,AddChar.zero_apply]
    rw [show x+u*x+u*(u*x) = 0 by linear_combination x*z,AddChar.map_zero_eq_one]
  have e (d : Steps p) : cube v s a d =
      amp v s d * amp v (u.val • s) d * amp v (u.val • u.val • s) d := by
    rw [cube,phase v s d a,phase v s (a+d) a,phase v _ d a]
  rw [funext e]
  exact triple_only v _ _ _ k

theorem product_turn (hg : Binary.Generated g)
    (ha : orderOf a.toMul = 3) (hb : orderOf b.toMul = 4)
    (q : Quiet v) (odd : ∀ n, Odd n → 3 ∣ n → ¬ Live v (mode p n))
    (s : Char p) (d : Steps p) :
    power v s (b+d) * power v s (b+(a+d)) * power v s (b+(a+(a+d))) =
    power v s d * power v s (a+d) * power v s (a+(a+d)) := by
  have inv (t : Char p) (r : Steps p) : cube v t a (a+r) = cube v t a r := by
    simp only [cube,cycle ha]
    ring
  have t (r : Steps p) :
      power v s r * power v s (a+r) * power v s (a+(a+r)) =
      cube v s a r * cube v (-s) a r := by unfold power cube; ring
  rw [add_left_comm b a d,add_left_comm b a (a+d),add_left_comm b a d,t,t,
      transfer hg ha hb q (cube_only v s ha) odd (inv _) d,
      transfer hg ha hb q (cube_only v (-s) ha) odd (inv _) d]

assert_kernel_only product_turn
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold.Rings
