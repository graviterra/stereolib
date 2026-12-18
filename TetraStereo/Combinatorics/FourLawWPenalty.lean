import TetraStereo.Combinatorics.FourLawWTotal

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n p : ℕ} [NeZero n] {x b : Word n} {f g : Scalar n} {t : ℝ}

/-- Only competitors missing at least two marks incur a penalty. -/
def charge (b z : Word n) : ℝ := if z = b then 0 else missing b z - 1
def pairCost (x b : Word n) (h f : Scalar n) : ℝ :=
  ∑ z ∈ blocks x, charge b z * h z * f z

theorem charge_nonneg (hb : b ∈ blocks x) {z : Word n} (hz : z ∈ blocks x) :
    0 ≤ charge b z := by
  rw [charge]
  split
  · exact le_rfl
  next h =>
    exact sub_nonneg.mpr (apart ((block_wt hb).trans (block_wt hz).symm) (Ne.symm h))

theorem subtract_cost (hb : b ∈ blocks x) (f : Scalar n) :
    scoreAt x b f = f b ^ 2 - pairCost x b f f := by
  have eq (z : Word n) : margin b f z =
      (if z=b then f b ^ 2 else 0) - charge b z * f z * f z := by
    by_cases e : z = b
    · simp [e,charge,margin,missing_self]
    rw [if_neg e,charge,if_neg e,margin]
    ring
  simp only [scoreAt,eq,sum_sub_distrib,sum_ite_eq',if_pos hb,pairCost]

def Dual (x b : Word n) (h : Scalar n) :=
  pairCost x b h h ≤ 1 ∧ ∀ f, Order raw 2 f → pairCost x b h f = f b

theorem forbid {h : Scalar n} (hb : b ∈ blocks x) (w : Dual x b h) : ¬ Forced x b := by
  rintro ⟨f,o,pos⟩
  have q : 0 ≤ pairCost x b f f - 2*f b * pairCost x b h f +
      f b^2 * pairCost x b h h := by
    unfold pairCost
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_nonneg fun z hz => ?_
    nlinarith only [mul_nonneg (charge_nonneg hb hz) (sq_nonneg (f z - f b*h z))]
  rw [w.2 _ o] at q
  rw [subtract_cost hb] at pos
  nlinarith only [pos,q,mul_le_mul_of_nonneg_left w.1 (sq_nonneg (f b))]

def Optimal (x b : Word n) (h : Scalar n) :=
  Order raw 2 h ∧ h b = 1 ∧
    ∀ f, Order raw 2 f → pairCost x b h f = pairCost x b h h * f b

theorem obstruction {h : Scalar n} (o : Optimal x b h) (hi : 1 ≤ pairCost x b h h) :
    Dual x b (fun z => h z / pairCost x b h h) := by
  have pos : 0 < pairCost x b h h := by linarith
  have norm (f : Scalar n) : pairCost x b (fun z => h z / pairCost x b h h) f =
      pairCost x b h f / pairCost x b h h := by
    conv_rhs => lhs; unfold pairCost
    rw [sum_div]
    exact sum_congr rfl fun _ _ => by ring
  constructor
  · rw [norm]
    have a : pairCost x b h (fun z => h z / pairCost x b h h) =
        pairCost x b h h / pairCost x b h h := by
      conv_rhs => lhs; unfold pairCost
      rw [sum_div]
      exact sum_congr rfl fun _ _ => by ring
    rw [a,div_self pos.ne',div_le_iff₀ pos,one_mul]
    exact hi
  intro f of'
  rw [norm,o.2.2 f of',mul_div_cancel_left₀ _ pos.ne']

theorem cutoff_optimal {h : Scalar n} (hb : b ∈ blocks x) (o : Optimal x b h) :
    Forced x b ↔ pairCost x b h h < 1 := by
  constructor
  · intro h0
    exact lt_of_not_ge fun hi => forbid hb (obstruction o hi) h0
  intro lo
  exact ⟨h,o.1,by rw [subtract_cost hb,o.2.1,one_pow];exact sub_pos.mpr lo⟩

assert_kernel_only forbid
assert_kernel_only cutoff_optimal

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
