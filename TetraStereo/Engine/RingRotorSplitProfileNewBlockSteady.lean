import TetraStereo.Engine.RingRotorSplitProfileNewBlockClock

/-!
# Two-block certificates outside the switching intervals

Only the direct and reciprocal sums on each of two blocks are needed
to certify a plateau even with an infinite continuation.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse
namespace Block
open Response

variable {A B P Q p q x y z l h s : ℝ}

private theorem log_trap {r : ℝ} (hp : 0 ≤ p) (hA : 0 < A) (hr : 0 ≤ r)
    (hl : shunt p A ≤ x) (hu : x ≤ A+r) :
    |log x - log A| ≤ p*A + r/A := by
  have hb : 0 < shunt p A := by unfold shunt; positivity
  have low := log_le_log hb hl
  rw [shunt,log_div hA.ne' (by positivity)] at low
  have high := log_le_log (hb.trans_le hl) hu
  rw [show A+r = A * (1+r/A) by rw [mul_add,mul_one,mul_div_cancel₀ _ hA.ne'],
    log_mul hA.ne' (by positivity)] at high
  have hi := log_le_sub_one_of_pos (show 0 < 1+p*A by positivity)
  have hj := log_le_sub_one_of_pos (show 0 < 1+r/A by positivity)
  exact abs_le.mpr ⟨by linarith [div_nonneg hr hA.le],by linarith [mul_nonneg hp hA.le]⟩

def steadyError (high : Bool) (A B P Q l h : ℝ) :=
  if high then Q/P + exp (2*h)/P/B + A*(P/exp (2*l))
  else P/exp (2*l)*A + (B+exp (2*h)/Q)/A

theorem steady (high : Bool) (a : Stage A (P/exp (2*s)) x y)
    (b : Stage B (Q/exp (2*s)) y z) (hs : s ∈ Icc l h)
    (hA : 0 < A) (hB : 0 < B) (hP : 0 < P) (hQ : 0 < Q) :
    |log x - (if high then 2*s-log P else log A)| ≤ steadyError high A B P Q l h := by
  have hl := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.1 (by norm_num : (0:ℝ) ≤ 2))
  have hh := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by norm_num : (0:ℝ) ≤ 2))
  have hp := div_le_div_of_nonneg_left hP.le (exp_pos _) hl
  cases high
  · simp only [Bool.false_eq_true,if_false,steadyError]
    have hy : shunt (P/exp (2*s)) y ≤ y :=
      div_le_self a.tail (le_add_of_nonneg_right (mul_nonneg a.q₀ a.tail))
    have hu := a.hi.trans (add_le_add le_rfl (hy.trans (b.reciprocal (by positivity))))
    rw [inv_div] at hu
    exact (log_trap a.q₀ hA (by positivity) a.direct hu).trans
      (add_le_add (mul_le_mul_of_nonneg_right hp hA.le)
        (div_le_div_of_nonneg_right (add_le_add le_rfl
          (div_le_div_of_nonneg_right hh hQ.le)) hA.le))
  · simp only [if_true,steadyError]
    have ab := a.chain b
    have low := (Response.mono ab.q₀ hB.le (le_add_of_nonneg_left hA.le)).trans ab.direct
    have he : shunt (P/exp (2*s)+Q/exp (2*s)) B =
        shunt (Q/exp (2*s)+B⁻¹) (exp (2*s)/P) := by
      rw [shunt,shunt]
      field_simp
      ring
    rw [he] at low
    have hu := a.reciprocal (by positivity)
    rw [inv_div,add_comm A] at hu
    have hb := log_trap (by positivity) (by positivity) hA.le low hu
    have he' : (Q/exp (2*s)+B⁻¹)*(exp (2*s)/P)+A/(exp (2*s)/P) =
        Q/P + exp (2*s)/P/B + A*(P/exp (2*s)) := by field_simp
    rw [log_div (exp_pos _).ne' hP.ne',log_exp,he'] at hb
    exact hb.trans (add_le_add (add_le_add le_rfl
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh hP.le) hB.le))
      (mul_le_mul_of_nonneg_left hp hA.le))

variable {S : ℕ → ℝ} {a d : ℝ} {u n : ℕ} {N : Option ℕ}

def quiet (high : Bool) (a : ℝ) (S : ℕ → ℝ) (u n : ℕ) (l h : ℝ) :=
  steadyError high (direct a S 0 u) (direct a S u n)
    (resistance S 0 u) (resistance S u n) l h

theorem steady_log (high : Bool) (ha : 0 < a) (hS : S 0 = 0) (hu : 0 < u)
    (hun : u < n) (hn : covers n N) (hs : s ∈ Icc l h) :
    |energy (tail ha S 0 N) s -
      (if high then s-log (resistance S 0 u)/2 else log (direct a S 0 u)/2)| ≤
        quiet high a S u n l h / 2 := by
  have h₀ := stage ha S hu.le (hn.mono hun.le) s
  rw [hS,exp_zero,one_pow,one_mul] at h₀
  have hm := steady high h₀ (stage ha S hun.le hn s) hs
    (direct_pos ha.le S hu) (direct_pos ha.le S hun) (resistance_pos S hu)
    (resistance_pos S hun)
  unfold energy quiet
  rw [abs_le] at hm ⊢
  cases high <;> simp only [Bool.false_eq_true,if_false,if_true] at hm ⊢ <;>
    constructor <;> linarith

theorem plateau (high : Bool) (ha : 0 < a) (hS : S 0 = 0) (hu : 0 < u)
    (hun : u < n) (hn : covers n N) (hd : 0 < d)
    (hl : l ≤ s) (hh : s+d ≤ h) (he : quiet high a S u n l h < d^2/2) :
    Plateau (tail ha S 0 N) s d := by
  have hx := abs_le.mp (steady_log high ha hS hu hun hn
    (show s ∈ Icc l h from ⟨hl,by linarith⟩))
  have hy := abs_le.mp (steady_log high ha hS hu hun hn
    (show s+d ∈ Icc l h from ⟨by linarith,hh⟩))
  refine ⟨d,hd,?_⟩
  cases high
  · left
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ hd]
    simp only [Bool.false_eq_true,if_false] at hx hy
    linarith
  · right
    rw [lt_sub_iff_add_lt,lt_div_iff₀ hd]
    simp only [if_true] at hx hy
    linarith

assert_kernel_only steady
assert_kernel_only steady_log
assert_kernel_only plateau
end Block
end TetraStereo.Engine.RingSaddle.Profile
end
