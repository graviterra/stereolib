import Mathlib.Algebra.Group.Units.Equiv
import TetraStereo.Combinatorics.UniversalRecoverNormalize

/-! # Repeating a whole block multiplies every pooled observation by the square of its multiplicity -/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic
open Finset
variable {n p k : ℕ} [NeZero n] [NeZero p]

private theorem sum_values (f : ZMod n → ℕ) : ∑ i, f i = ∑ j ∈ range n, f j := by
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
    (fun _ _ _ _ e => ZMod.val_injective n e) ?_ (fun i _ => by simp)
  exact fun j hj => ⟨j,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hj)⟩

omit [NeZero p] in
private theorem sum_blocks (f : ZMod p → ℕ) (t : ℕ) :
    ∑ j ∈ range (t*p), f j = t * ∑ j ∈ range p, f j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.succ_mul]
    simp

private theorem sum_cover (h : p ∣ n) (e : n = k*p) (f : ZMod p → ℕ) :
    ∑ j, f (ZMod.castHom h (ZMod p) j) = k * ∑ i, f i := by
  rw [sum_values, sum_values f]
  simp only [map_natCast]
  rw [e, sum_blocks]

/-- Both coordinates of a launch project independently, with multiplicity k. -/
theorem traffic_repeat {w : ℕ → Bool} (hw : Word p w) (e : n = k*p) (t : ℕ) :
    traffic (Defect.register n w) t = k^2 * traffic (Defect.register p w) t := by
  have h : p ∣ n := e.symm ▸ dvd_mul_left p k
  let π := ZMod.castHom h (ZMod p)
  let y := Defect.register p w
  let f (d a : ZMod p) : ℕ := if y a ≠ y (a+d) ∧ y a ≠ y (a+t*d) then 1 else 0
  have lift (i : ZMod n) : Defect.register n w i = y (π i) := by
    simp only [Defect.register,y,π,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
    exact hw.1 _
  have row (d : ZMod n) : ∑ a, f (π d) (π a) = k * ∑ a, f (π d) a := sum_cover h e _
  have outer : ∑ d, ∑ a, f (π d) a = k * ∑ d, ∑ a, f d a :=
    sum_cover h e (fun d => ∑ a, f d a)
  calc
    _ = ∑ d, ∑ a, f (π d) (π a) := by
      simp only [traffic,lift,map_add,map_mul,map_natCast,f]
    _ = _ := by
      simp only [row,← mul_sum,outer,← mul_assoc,pow_two]
      rfl

private theorem spread_factor {u : ℕ} (w : ZMod n → Bool) (e : n = k*p)
    (hu : u.Coprime p) : spread w (k*u) = spread w k := by
  have h : p ∣ n := e.symm ▸ dvd_mul_left p k
  let π := ZMod.castHom h (ZMod p)
  let σ := (ZMod.unitOfCoprime u hu).mulLeft
  let f (i : ZMod p) := ∑ a : ZMod n, if w a ≠ w (a + k * i.val) then 1 else 0
  have lift (d : ZMod n) : (k : ZMod n) * d = k * (π d).val := by
    simp only [π,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
    apply ZMod.val_injective n
    conv_lhs => rw [← ZMod.natCast_zmod_val d]
    rw [← Nat.cast_mul,← Nat.cast_mul,ZMod.val_natCast,ZMod.val_natCast]
    generalize d.val = r
    rw [e,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_mod]
  have base : spread w k = k * ∑ i, f i := by
    rw [← sum_cover h e f]
    unfold spread
    exact sum_congr rfl (fun d _ => by rw [lift d])
  rw [base,← Equiv.sum_comp σ f,← sum_cover h e (fun i => f (σ i))]
  unfold spread
  apply sum_congr rfl
  intro d _
  rw [Nat.cast_mul,mul_assoc,lift (u*d),map_mul,map_natCast]
  rfl

/-- Only the gcd of time with ring size matters to spread. -/
theorem spread_gcd (w : ZMod n → Bool) (t : ℕ) : spread w t = spread w (t.gcd n) := by
  have pos := Nat.gcd_pos_of_pos_right t (NeZero.pos n)
  have e := (Nat.mul_div_cancel' (Nat.gcd_dvd_right t n)).symm
  letI : NeZero (n / t.gcd n) := ⟨by
    intro eq
    rw [eq,mul_zero] at e
    exact NeZero.ne n e⟩
  have z := spread_factor w e (Nat.coprime_div_gcd_div_gcd pos)
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left t n)] at z

assert_kernel_only spread_gcd
assert_kernel_only traffic_repeat
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
