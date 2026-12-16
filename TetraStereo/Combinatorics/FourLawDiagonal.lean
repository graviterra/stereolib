import TetraStereo.Combinatorics.FourLawCutoff

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law
variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

theorem symmetry (x y : ZMod n → Bool) (k : ℕ) : row k x y = row k y x := by
  have sym (a b : ZMod n → Bool) : corr a b = corr b a := by
    simp only [corr,mul_comm]
  apply mul_left_cancel₀ (has_frame n).ne'
  rw [← stable_sum (fixed k y),← stable_sum (fixed k x)]
  unfold row
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (· ^ k) (sym _ _)

theorem corr_order (x : ZMod n → Bool) (k : ℕ) :
    Order raw k (fun y => corr x y ^ k) := by
  have a : Order raw 1 (corr x) := by
    apply ((Order.const (n:ℝ)).raise (by decide : 0 ≤ 1)).add
    apply Order.sum'
    intro i
    have h : Order raw 1 (fun y : ZMod n → Bool => spin (y i)) := by
      have e : (fun y : ZMod n → Bool => spin (y i)) = product [i] := by
        funext y; rw [cons_prod,nil_prod,mul_one]
      rw [e]; exact prod_order [i]
    exact (Order.const (spin (x i))).mul h
  induction k with
  | zero => simpa only [pow_zero] using (Order.const (site := @raw (ZMod n)) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul a

theorem same_row (h : scans k w = scans k v) (x : ZMod n → Bool) :
    row k x w = row k x v := by
  have a := unit_pool h (corr_order x k)
  rw [← views_sum,← views_sum] at a
  exact a

theorem same_moment (h : scans k w = scans k v) (x : ZMod n → Bool) :
    moment k x w = moment k x v := by
  have a := same_row h x
  rw [row_eq,row_eq,mul_right_inj' (by positivity : (2:ℝ)^k ≠ 0)] at a
  exact_mod_cast a

theorem symmetric_moment (x y : ZMod n → Bool) (k : ℕ) :
    moment k x y = moment k y x := by
  have a := symmetry x y k
  rw [row_eq,row_eq,mul_right_inj' (by positivity : (2:ℝ)^k ≠ 0)] at a
  exact_mod_cast a

theorem bucket : scans k w = scans k v ↔
    moment k w w = moment k v v ∧ moment k w w = moment k w v := by
  constructor
  · intro h
    exact ⟨(same_moment h w).trans ((symmetric_moment _ _ k).trans
      (same_moment h v)),same_moment h w⟩
  rintro ⟨a,b⟩
  apply moment_law.mp
  rw [Tie,symmetric_moment v w,← a,b]

assert_kernel_only bucket

end Law

end
end TetraStereo.Four
