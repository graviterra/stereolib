import TetraStereo.Engine.RingRotorSplitGapsBox

/-! # Exponential rates from unweighted sampled extrema, with the first sample excluded -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

variable {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {u w k : ℕ → ℕ}
  {α a b c p q r l h z : ℝ} {up : Bool}

/-- Control the closed grid, and witness both records on its right endpoints. -/
structure Sample (S : ℕ → ℝ) (i j : ℕ) (L a p ε : ℝ) : Prop where
  box : ∀ r, i ≤ r → r ≤ j → S r ≤ (a+ε)*L ∧ -S r ≤ (p+ε)*L
  top : ∃ r ∈ Finset.Ico i j, (a-ε)*L ≤ S (r+1)
  bot : ∃ r ∈ Finset.Ico i j, (p-ε)*L ≤ -S (r+1)

theorem sample_rates (ha : 0 ≤ α) (hL : Tendsto L atTop atTop)
    (hb : 0 < b) (hk : ∀ᶠ n in atTop, (k n : ℝ) ≤ b*L n^2)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Sample (S n) (u n) (k n) (L n) a p ε) :
    Rates L α S u k a p := by
  constructor
  · refine Rate.box hL (Rate.quadratic hL (show 0 < b*(1+α)^2 by positivity)) ?_
    intro ε he
    filter_upwards [hk,hs ε he] with n hj ht
    constructor
    · obtain ⟨i,hi,hx⟩ := ht.top
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun j => (exp (S n (j+1))+α*exp (S n j))^2) (fun _ _ => sq_nonneg _) hi)
      rw [two_mul,exp_add,← sq]
      exact pow_le_pow_left₀ (exp_pos _).le ((exp_le_exp.mpr hx).trans
        (le_add_of_nonneg_right (by positivity))) _
    · unfold direct
      refine (Finset.sum_le_sum (g := fun _ => ((1+α)*exp ((a+ε)*L n))^2) ?_).trans ?_
      · intro i hi
        obtain ⟨hi,hj'⟩ := Finset.mem_Ico.mp hi
        rw [add_mul,one_mul]
        exact pow_le_pow_left₀ (by positivity) (add_le_add
          (exp_le_exp.mpr (ht.box (i+1) (by omega) hj').1)
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (ht.box i hi hj'.le).1) ha)) _
      · rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,two_mul,exp_add]
        have hcard : ((k n - u n : ℕ) : ℝ) ≤ b*L n^2 :=
          le_trans (by exact_mod_cast Nat.sub_le (k n) (u n)) hj
        refine (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans (le_of_eq ?_)
        ring
  · refine Rate.box hL (Rate.quadratic hL hb) ?_
    intro ε he
    filter_upwards [hk,hs ε he] with n hj ht
    constructor
    · obtain ⟨i,hi,hx⟩ := ht.bot
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => exp (-(2*S n (j+1))))
        (fun _ _ => (exp_pos _).le) hi)
      rw [exp_le_exp]
      linarith
    · unfold resistance
      refine (Finset.sum_le_sum (g := fun _ => exp (2*((p+ε)*L n))) ?_).trans ?_
      · intro i hi
        obtain ⟨hi,hj'⟩ := Finset.mem_Ico.mp hi
        rw [exp_le_exp]
        linarith [(ht.box (i+1) (by omega) hj').2]
      · rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (le_trans (by exact_mod_cast Nat.sub_le (k n) (u n)) hj) (exp_pos _).le

assert_kernel_only sample_rates

end TetraStereo.Engine.RingSaddle.Profile.Block
