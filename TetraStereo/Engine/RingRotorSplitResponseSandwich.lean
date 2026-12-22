import TetraStereo.Engine.RingRotorSplitResponseClock

/-!
# First-range sandwich without a regular hitting-time assumption

The same prefix bounds both sides of the log information, independent
of every subsequent drift. The upper and lower records may occur in either order.
-/
set_option autoImplicit false
noncomputable section
open Real Filter Set Topology
namespace TetraStereo.Engine.RingSaddle.Response.Clock
variable {a t M m E : ℝ} {S : ℕ → ℝ} {k : ℕ} {N : Option ℕ}

/-- The initial value enters the enclosure. Witnesses for both extrema
are required among positive indices, up to the specified error. -/
structure Span (S : ℕ → ℝ) (k : ℕ) (M m E : ℝ) : Prop where
  box : ∀ i ≤ k, m - E ≤ S i ∧ S i ≤ M + E
  top : ∃ i < k, M - E ≤ S (i+1)
  bot : ∃ i < k, S (i+1) ≤ m + E

def charge (a : ℝ) (k : ℕ) := (k : ℝ) * (1 + a)^2

theorem Span.one (h : Span S k M m E) (ha : 0 ≤ a) : 1 ≤ charge a k := by
  obtain ⟨i,hi,_⟩ := h.top
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ k by omega))
    (one_le_pow₀ (by linarith))

theorem Span.direct (h : Span S k M m E) (ha : 0 ≤ a) (hs : S 0 = 0) :
    exp (2*(M-E)) ≤ W a (rows S k) ∧
    W a (rows S k) ≤ charge a k * exp (2*(M+E)) := by
  rw [(sums hs a k).1]
  constructor
  · obtain ⟨i,hi,hx⟩ := h.top
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => (exp (S (j+1))+a*exp (S j))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hi))
    rw [two_mul,exp_add,← sq]
    exact pow_le_pow_left₀ (exp_pos _).le ((exp_le_exp.mpr hx).trans
      (le_add_of_nonneg_right (by positivity))) _
  · refine (Finset.sum_le_sum (g := fun _ => ((1 + a)*exp (M+E))^2) ?_).trans ?_
    · intro i hi
      replace hi := Finset.mem_range.mp hi
      rw [add_mul,one_mul]
      exact pow_le_pow_left₀ (by positivity) (add_le_add (exp_le_exp.mpr (h.box (i+1) hi).2)
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h.box i hi.le).2) ha)) _
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,charge,two_mul,exp_add (M+E) (M+E)]
      exact le_of_eq (by ring)

theorem Span.reciprocal (h : Span S k M m E) (ha : 0 ≤ a) (hs : S 0 = 0) :
    exp (-(2*(m+E))) ≤ Q (rows S k) ∧
    Q (rows S k) ≤ charge a k * exp (-(2*(m-E))) := by
  rw [(sums hs a k).2]
  constructor
  · obtain ⟨i,hi,hx⟩ := h.bot
    exact (exp_le_exp.mpr (by linarith : -(2*(m+E)) ≤ -(2*S (i+1)))).trans
      (Finset.single_le_sum (f := fun j => exp (-(2*S (j+1)))) (fun _ _ => (exp_pos _).le)
        (Finset.mem_range.mpr hi))
  · refine (Finset.sum_le_sum (g := fun _ => exp (-(2*(m-E)))) ?_).trans ?_
    · intro i hi
      rw [exp_le_exp]
      linarith [(h.box (i+1) (Finset.mem_range.mp hi)).1]
    · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by linarith))) (exp_pos _).le

private theorem lower {B t W Q : ℝ} (ht : 0 < t) (hb : 0 < B) (hq : 0 < Q)
    (hw : B ≤ W) (hs : Q * B ≤ t) : B / 2 ≤ W / (1 + Q * W / t) := by
  have hw' := hb.trans_le hw
  rw [le_div_iff₀ (by positivity)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hs hw'.le,mul_le_mul_of_nonneg_right hw ht.le]

theorem Span.sandwich (h : Span S k M m E) (ha : 0 ≤ a) (hs : S 0 = 0)
    (hn : Covers k N) :
    |log (read a S N (exp (2*(M-m)))) - 2*M| ≤ 2*E + log (2*charge a k) := by
  let C := charge a k
  have hc : 1 ≤ C := h.one ha
  have hc' : 0 < C := by linarith
  obtain ⟨hw,hw'⟩ := h.direct ha hs
  obtain ⟨hq,hq'⟩ := h.reciprocal ha hs
  have hqp := (exp_pos _).trans_le hq
  obtain ⟨hl,hu⟩ := bounds (S := S) ha (exp_pos (2*(M-m))) hn
  have hB : exp (2*(M-E))/C ≤ W a (rows S k) :=
    (div_le_self (exp_pos _).le hc).trans hw
  have hQ : Q (rows S k) * (exp (2*(M-E))/C) ≤ exp (2*(M-m)) := by
    refine (mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ exp (2*(M-E))/C)).trans ?_
    change C * _ * (_ / C) ≤ _
    rw [mul_comm C, mul_assoc, mul_div_cancel₀ _ hc'.ne', ← exp_add, exp_le_exp]
    linarith
  have hlo := (lower (exp_pos _) (by positivity) hqp hB hQ).trans hl
  have hr : exp (2*(M-m))/Q (rows S k) ≤ exp (2*(M+E)) := by
    rw [div_le_iff₀ hqp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith
  have hhi : read a S N (exp (2*(M-m))) ≤ 2*C * exp (2*(M+E)) := by
    refine (hu hqp).trans ((add_le_add hw' hr).trans ?_)
    change C * _ + _ ≤ _
    nlinarith only [le_mul_of_one_le_left (exp_pos (2*(M+E))).le hc]
  have hb : 0 < exp (2*(M-E))/C/2 := by positivity
  have l := log_le_log hb hlo
  have u := log_le_log (hb.trans_le hlo) hhi
  rw [log_div (by positivity) (by norm_num),log_div (exp_pos _).ne' hc'.ne',log_exp] at l
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at u
  change _ ≤ _ + log (2*C)
  rw [log_mul (by norm_num) hc'.ne']
  rw [log_mul (by norm_num) hc'.ne'] at u
  exact abs_le.mpr ⟨by linarith,by linarith⟩

assert_kernel_only Span.sandwich
end TetraStereo.Engine.RingSaddle.Response.Clock
