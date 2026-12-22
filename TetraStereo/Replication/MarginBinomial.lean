import TetraStereo.Replication.MarginCover
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A binomial layer estimate and a logarithmic bound on the number of sign rows. -/

noncomputable section
namespace Replication.Margin
open Finset Real

private def term (d : ℕ) (a b : ℝ) (i : ℕ) := a^i * b^(d-i) * (d.choose i : ℝ)

private lemma adjacent {d i : ℕ} (hi : i < d) (a b : ℝ) :
    term d a b (i+1) * ((i:ℝ)+1) * b = term d a b i * (d-(i:ℝ)) * a := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq d i)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi.le, Nat.cast_add, Nat.cast_one] at h
  unfold term
  rw [show d-i = d-(i+1)+1 by omega, pow_succ a, pow_succ b]
  linear_combination (a^i * a * b^(d-(i+1)) * b)*h

private lemma mode {d l : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : l ≤ d)
    (he : d*a = l*(a+b)) (j : ℕ) (hj : j ≤ d) : term d a b j ≤ term d a b l := by
  have hn (i : ℕ) : 0 ≤ term d a b i := by unfold term; positivity
  rcases le_total j l with h|h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj' ih =>
      refine le_trans ?_ (ih (by omega))
      apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*b by positivity)
      rw [← mul_assoc (term d a b (j+1)), adjacent (by omega)]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hn j)
      have hle : (j:ℝ)+1 ≤ l := by exact_mod_cast hj'
      linarith only [he,mul_le_mul_of_nonneg_right hle (add_pos ha hb).le,ha]
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj' ih =>
      refine le_trans ?_ (ih (by omega))
      apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*b by positivity)
      rw [← mul_assoc (term d a b (j+1)), adjacent (by omega)]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hn j)
      have hle : (l:ℝ) ≤ j := by exact_mod_cast hj'
      linarith only [he,mul_le_mul_of_nonneg_right hle (add_pos ha hb).le,hb]

theorem binomial_layer {d l : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hl : l ≤ d)
    (he : (d : ℝ)*(1-t) = 2*l) :
    (2:ℝ)^d ≤ (d+1 : ℝ) * d.choose l *
      exp (d * (((1+t)*log (1+t) + (1-t)*log (1-t))/2)) := by
  have a : 0 < 1-t := by linarith
  have b : 0 < 1+t := by linarith
  have power : exp (d * (((1+t)*log (1+t) + (1-t)*log (1-t))/2)) =
      (1-t)^l * (1+t)^(d-l) := by
    have h : (d : ℝ) * (((1+t)*log (1+t) + (1-t)*log (1-t))/2) =
        l*log (1-t) + ((d-l : ℕ) : ℝ)*log (1+t) := by
      rw [Nat.cast_sub hl]
      linear_combination ((log (1-t)-log (1+t))/2)*he
    rw [h,exp_add,exp_nat_mul,exp_nat_mul,exp_log a,exp_log b]
  have bound := sum_le_sum (s := range (d+1))
    (fun j hj => mode a b hl (by linarith) j (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at bound
  unfold term at bound
  rw [← add_pow, show 1-t+(1+t) = 2 by ring] at bound
  rw [power]
  exact bound.trans_eq (by ring)

private lemma size_lower {d l : ℕ} (hl : 0 < l) (hl' : l ≤ d/2) :
    d ≤ d.choose l := by
  have h : d.choose 1 ≤ d.choose l := by
    induction l, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  simpa using h

theorem layer_share {d l : ℕ} (hl : 0 < l) (hl' : l ≤ d/2) :
    d.choose l ≤ 2*d*(d.choose l / d) ∧ (d.choose l / d)*d ≤ d.choose l := by
  have hd : 0 < d := by omega
  have h := size_lower hl hl'
  refine ⟨?_, Nat.div_mul_le_self _ _⟩
  have lo := Nat.div_pos h hd
  have he := Nat.lt_mul_div_succ (d.choose l) hd
  have hs := Nat.mul_le_mul_left d (show 1 ≤ (d.choose l)/d from lo)
  rw [mul_add, mul_one] at he
  rw [mul_one] at hs
  rw [mul_assoc, two_mul]
  omega

/-- A real inequality suffices to enforce the integer counting condition. -/
theorem enough_lists {B h m d A : ℕ} (hB : 0 < B) (hA : 0 < A)
    (hm : B*(d:ℝ)*log A < h*(m:ℝ)) :
    A^d * (B-h)^m < B^m := by
  have hBR : (0:ℝ) < B := by exact_mod_cast hB
  have hAR : (0:ℝ) < A := by exact_mod_cast hA
  have hpos : 0 < m := by
    by_contra! h
    have hn := log_nonneg (show 1 ≤ (A:ℝ) by exact_mod_cast hA)
    rw [show m = 0 by omega, Nat.cast_zero,mul_zero] at hm
    exact (not_lt_of_ge (mul_nonneg (by positivity) hn)) hm
  by_cases hh : B ≤ h
  · rw [Nat.sub_eq_zero_of_le hh, zero_pow hpos.ne', mul_zero]
    positivity
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega)]
  have hb : (0:ℝ) < (B:ℝ)-h := sub_pos.mpr (by exact_mod_cast (lt_of_not_ge hh))
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  have he := log_le_sub_one_of_pos (div_pos hb hBR)
  rw [log_div hb.ne' hBR.ne'] at he
  have hn := mul_le_mul_of_nonneg_right he hBR.le
  rw [sub_mul _ (1:ℝ),div_mul_cancel₀ _ hBR.ne'] at hn
  apply lt_of_mul_lt_mul_right _ hBR.le
  linarith only [hm, mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) m)]

private lemma tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b*log b - a*log a ≤ (b-a)*(log b + 1) := by
  have h := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h
  have hm := mul_le_mul_of_nonneg_right h ha.le
  rw [sub_mul _ (1 : ℝ), div_mul_cancel₀ _ ha.ne'] at hm
  linarith only [hm]

private lemma rate_loss {x t d : ℝ} (hx : 0 ≤ x) (hd : 1 ≤ d) (hxt : x ≤ t)
    (ht : t < 1) (hlo : 2 ≤ d*(1-t)) (hhi : d*(t-x) ≤ 4) :
    exp (d * (((1+t)*log (1+t) + (1-t)*log (1-t))/2)) ≤
      d^2 * exp (d * (((1+x)*log (1+x) + (1-x)*log (1-x))/2)) := by
  have he : log (1+t) - log (1-t) ≤ log d := by
    rw [← log_div (by linarith) (by linarith)]
    exact log_le_log (div_pos (by linarith) (by linarith)) ((div_le_iff₀ (by linarith)).mpr
      (by linarith))
  have hr : ((1+t)*log (1+t)+(1-t)*log (1-t))/2 -
      ((1+x)*log (1+x)+(1-x)*log (1-x))/2 ≤ (t-x)*log d/2 := by
    linarith only [tangent (show 0 < 1+x by linarith) (show 0 < 1+t by linarith),
      tangent (show 0 < 1-x by linarith) (show 0 < 1-t by linarith),
      mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hxt)]
  have hp : exp (2 * log d) = d^2 := by rw [two_mul, exp_add, exp_log (by linarith), pow_two]
  rw [← hp, ← exp_add]
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ d),
    mul_le_mul_of_nonneg_right hhi (log_nonneg hd)]

/-- Select a Hamming layer just below the target error percentage. -/
theorem nearby_layer {d : ℕ} {x : ℝ} (hx : 0 ≤ x) (hd : 6 ≤ (d:ℝ)*(1-x)) :
    ∃ l : ℕ, ∃ t : ℝ, 0 < l ∧ l ≤ d/2 ∧ 0 ≤ t ∧ t < 1 ∧
      d*(1-t) = (2:ℝ)*l ∧ 2 ≤ (d:ℝ)*(t-x) ∧ (d:ℝ)*(t-x) ≤ 4 := by
  have h6 : 6 ≤ (d:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hpos : 0 < (d:ℝ) := by linarith
  let l := ⌊(d:ℝ)*(1-x)/2 - 1⌋₊
  let t : ℝ := 1-2*l/d
  have he : d*(1-t) = (2:ℝ)*l := by unfold t; field_simp; ring
  have hl : (l:ℝ) ≤ (d:ℝ)*(1-x)/2 - 1 := Nat.floor_le (by linarith)
  have hl' : (d:ℝ)*(1-x)/2 - 1 < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hlo : 0 < (l:ℝ) := by linarith
  have hle : (l:ℝ)*2 ≤ d := by nlinarith
  have hle' : l*2 ≤ d := by exact_mod_cast hle
  refine ⟨l,t,by exact_mod_cast hlo,by omega,?_,?_,he,?_,?_⟩
  · nlinarith
  · nlinarith
  · linarith
  · linarith

theorem layer_lists {d m l : ℕ} {x t : ℝ}
    (hx : 0 ≤ x) (hl : 0 < l) (hl' : l ≤ d/2) (ht : 0 ≤ t) (ht' : t < 1)
    (he : d*(1-t) = (2:ℝ)*l) (hlo : 2 ≤ (d:ℝ)*(t-x)) (hhi : (d:ℝ)*(t-x) ≤ 4)
    (hm : 8*(d:ℝ)^7 * exp (d * (((1+x)*log (1+x) + (1-x)*log (1-x))/2)) < m) :
    (2*d^2+1)^d * (2^d - d.choose l / d)^m < (2^d)^m := by
  let H := d.choose l / d
  let E := exp (d * (((1+x)*log (1+x) + (1-x)*log (1-x))/2))
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hq : 0 < (d:ℝ) := by linarith
  have hxt : x ≤ t := by nlinarith
  have hb := binomial_layer ht ht' (show l ≤ d by omega) he
  have hr := rate_loss hx hp hxt ht' (by rw [he]; exact_mod_cast (show 2 ≤ 2*l by omega)) hhi
  have hC : (d.choose l : ℝ) ≤ 2*(d:ℝ)*H := by exact_mod_cast (layer_share hl hl').1
  have hH : 0 < H := Nat.div_pos (size_lower hl hl') (by omega)
  have hpow : (2:ℝ)^d ≤ 2*d*(2*d*H) * (d^2*E) := by
    refine hb.trans ?_
    apply mul_le_mul _ hr (by positivity) (by positivity)
    exact mul_le_mul (by linarith) hC (by positivity) (by positivity)
  apply enough_lists (by positivity) (by positivity)
  have hlog : log ((2*d^2+1 : ℕ) : ℝ) ≤ 2*(d:ℝ)^2 := by
    apply (log_le_sub_one_of_pos (by positivity)).trans
    push_cast
    linarith
  have hmul := mul_lt_mul_of_pos_left hm (by positivity : (0:ℝ) < H)
  have hL : 0 ≤ log ((2*d^2+1 : ℕ) : ℝ) := log_nonneg (Nat.one_le_cast.mpr (by omega))
  rw [Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (2*d*(2*d*H) * (d^2*E)) * d * (2*(d:ℝ)^2) := by
      apply mul_le_mul _ hlog hL (by unfold E; positivity)
      exact mul_le_mul_of_nonneg_right hpow hq.le
    _ < _ := by unfold E; linarith only [hmul]

private lemma incidence {d l : ℕ} (hl : 0 < l) (hl' : l ≤ d/2) (hle : 2*l+1 ≤ d)
    (z : ℝ) (hz : (d:ℝ)*(1-z) = 2*l+1) :
    FewErrors d (l-1) (d.choose l/d) z := by
  have hd : 0 < d := by omega
  have hc := Nat.add_one_mul_choose_eq (d-1) (l-1)
  rw [Nat.sub_add_cancel hd,Nat.sub_add_cancel hl] at hc
  have he : (d:ℝ) * (d-1).choose (l-1) = (d.choose l : ℝ)*l := by exact_mod_cast hc
  have hh : ((d.choose l/d : ℕ) : ℝ) * d ≤ d.choose l := by exact_mod_cast (layer_share hl hl').2
  have hl'' : (2:ℝ)*l+1 ≤ d := by exact_mod_cast hle
  unfold FewErrors
  rw [Nat.sub_add_cancel hl]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
  rw [← mul_assoc _ (1-z), hz]
  linarith only [he,hh,mul_le_mul_of_nonneg_left hl'' (Nat.cast_nonneg (α := ℝ)
    (d.choose l / d))]

theorem cover_parameters {d m : ℕ} {x : ℝ} (hx : 0 ≤ x) (hd : 6 ≤ (d:ℝ)*(1-x))
    (hm : 8*(d:ℝ)^7 * exp (d * (((1+x)*log (1+x) + (1-x)*log (1-x))/2)) < m) :
    ∃ (k h : ℕ) (z : ℝ), z < 1 ∧ 0 ≤ z ∧ (d:ℝ) ≤ (z-x)*((d^2 : ℕ) : ℝ) ∧
      FewErrors d k h z ∧ (2*d^2+1)^d * (2^d - h)^m < (2^d)^m := by
  obtain ⟨l,t,hl,hl',ht,ht',he,hlo,hhi⟩ := nearby_layer hx hd
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  let z := t - 1/d
  have hz : (d:ℝ)*(1-z) = 2*l+1 := by
    unfold z
    rw [show 1-(t-1/d) = 1-t+1/d by ring,mul_add,he,mul_one_div_cancel hp.ne']
  have hzt : z < t := sub_lt_self _ (by positivity)
  have hzx : 1 ≤ (d:ℝ)*(z-x) := by linarith only [hz,he,hlo]
  have hz' : 0 ≤ z := by nlinarith
  refine ⟨l-1, d.choose l/d,z, hzt.trans ht', hz', ?_,
    incidence hl hl' (by exact_mod_cast (show (2:ℝ)*l+1 ≤ d by nlinarith)) z hz, ?_⟩
  · rw [Nat.cast_pow]
    linarith only [mul_le_mul_of_nonneg_right hzx hp.le]
  exact layer_lists hx hl hl' ht ht' he hlo hhi hm

/-- Slightly raise the requested correlation to cover odd dimensions. -/
theorem odd_adjust {d m : ℕ} {x : ℝ} (hx : 0 ≤ x) (hd : 8 ≤ (d:ℝ)*(1-x))
    (hm : 8*(d:ℝ)^9 * exp (d * (((1+x)*log (1+x) + (1-x)*log (1-x))/2)) < m) :
    ∃ z : ℝ, 0 ≤ z ∧ 6 ≤ (d:ℝ)*(1-z) ∧ x*d/4 ≤ z*((d/2 : ℕ):ℝ)/2 ∧
      8*(d:ℝ)^7 * exp (d * (((1+z)*log (1+z) + (1-z)*log (1-z))/2)) < m := by
  have hd' : 8 ≤ (d:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hp : 0 < (d:ℝ) := by linarith
  let z := x + 2/d
  have he : (d:ℝ)*(z-x) = 2 := by unfold z; field_simp; ring
  have hzx : x ≤ z := by nlinarith
  have h6 : 6 ≤ (d:ℝ)*(1-z) := by linarith
  have hlt : z < 1 := by nlinarith
  have hz := hx.trans hzx
  have hle : (d:ℝ) ≤ 2*((d/2 : ℕ):ℝ)+1 := by exact_mod_cast (show d ≤ 2*(d/2)+1 by omega)
  refine ⟨z,hz,h6,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hle hz,he,hlt]
  have hr := rate_loss hx (by linarith : 1 ≤ (d:ℝ)) hzx hlt (by linarith) (by linarith)
  linarith only [hm,mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 8*(d:ℝ)^7)]

#print axioms binomial_layer
#print axioms layer_share
#print axioms enough_lists
#print axioms nearby_layer
#print axioms layer_lists
#print axioms cover_parameters
#print axioms odd_adjust

end Replication.Margin
