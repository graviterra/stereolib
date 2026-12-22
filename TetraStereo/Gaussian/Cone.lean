import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Coin inequality. The analytic reduction to the cone and box integrals
is distinguished from the valuation and pointwise estimates. -/
open Real MeasureTheory
noncomputable section
namespace GaussianNoise.Cone

theorem meet_loss {L : Type*} [Lattice L] (d : L → ℝ) (mono : Monotone d)
    (modular : ∀ a b, d (a ⊓ b) + d (a ⊔ b) = d a + d b) (s a b c : L) :
    d (a ⊓ b ⊓ c) ≥ d (s ⊓ a) + d (s ⊓ b) + d (s ⊓ c) - 2*d s := by
  have h := modular (s ⊓ a) (s ⊓ b)
  have k := modular ((s ⊓ a) ⊓ (s ⊓ b)) (s ⊓ c)
  have u : (s ⊓ a) ⊔ (s ⊓ b) ≤ s := sup_le inf_le_left inf_le_left
  have v : ((s ⊓ a) ⊓ (s ⊓ b)) ⊔ (s ⊓ c) ≤ s :=
    sup_le (inf_le_left.trans inf_le_left) inf_le_left
  have w : (s ⊓ a) ⊓ (s ⊓ b) ⊓ (s ⊓ c) ≤ a ⊓ b ⊓ c :=
    inf_le_inf (inf_le_inf inf_le_right inf_le_right) inf_le_right
  linarith [mono u, mono v, mono w]

def F (a b c : ℝ) := max (a+b-1) 0 + max (a+c-1) 0 + max (b+c-1) 0 -
  max (a+b+c-1) 0

lemma inactive {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ 1)
    (h : a+b ≤ 1) : F a b c ≤ 0 := by
  unfold F
  rw [max_eq_right (by linarith : a+b-1 ≤ 0)]
  have hh := le_max_left (a+b+c-1) 0
  have hk := le_max_right (a+b+c-1) 0
  rw [max_def (a+c-1), max_def (b+c-1)]
  split_ifs <;> linarith

lemma global {a b c : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1) :
    F a b c ≤ 1 ∧ (0 < F a b c → 1 < a+b ∧ 1 < a+c ∧ 1 < b+c) := by
  have h : 0 < F a b c → 1 < a+b ∧ 1 < a+c ∧ 1 < b+c := by
    intro hp
    have h1 : F a b c = F a c b := by
      unfold F; rw [add_comm c b, add_right_comm a c b]; ring
    have h2 : F a b c = F b c a := by
      unfold F; rw [add_comm b a, add_comm c a, add_comm (b+c) a, ← add_assoc]; ring
    refine ⟨lt_of_not_ge fun hn => hp.not_ge (inactive ha.1 hb.1 hc.2 hn), ?_, ?_⟩
    · exact lt_of_not_ge fun hn => hp.not_ge (h1 ▸ inactive ha.1 hc.1 hb.2 hn)
    · exact lt_of_not_ge fun hn => hp.not_ge (h2 ▸ inactive hb.1 hc.1 ha.2 hn)
  refine ⟨?_, h⟩
  by_contra! hn
  obtain ⟨h1,h2,h3⟩ := h (by linarith)
  unfold F at hn
  rw [max_eq_left (sub_nonneg.mpr h1.le), max_eq_left (sub_nonneg.mpr h2.le),
    max_eq_left (sub_nonneg.mpr h3.le)] at hn
  linarith [le_max_left (a+b+c-1) 0, ha.2, hb.2, hc.2]

def inside (x y z : ℝ) := 0 < x+y ∧ 0 < x+z ∧ 0 < y+z
def box (x y z : ℝ) := x ∈ Set.Icc (-1/3:ℝ) 0 ∧ y ∈ Set.Icc (-1/3:ℝ) 0 ∧
  z ∈ Set.Icc (-1/3:ℝ) 0

open Classical in
theorem envelope (P : ℝ → ℝ) (prob : ∀ t, P t ∈ Set.Icc (0:ℝ) 1)
    (mono : Monotone P) (symm : ∀ t, P (-t) = 1 - P t)
    (density : P 0 - P (-1/3) ≤ (2/5)*(1/3)) (x y z : ℝ) :
    F (P x) (P y) (P z) ≤ (if inside x y z then 1 else 0) -
      (if box x y z then 1/10 else 0) := by
  have h0 : P 0 = 1/2 := by have h := symm 0; rw [neg_zero] at h; linarith
  have imp (u v : ℝ) (h : 1 < P u + P v) : 0 < u+v := by
    by_contra! e
    have hh := mono (by linarith : u ≤ -v)
    rw [symm] at hh
    linarith
  have g := global (prob x) (prob y) (prob z)
  by_cases h : box x y z
  · rw [if_pos h]
    obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ := h
    have h1 := mono b
    have h2 := mono d
    have h3 := mono f
    unfold F
    rw [max_eq_right (by linarith : P x + P y - 1 ≤ 0),
      max_eq_right (by linarith : P x + P z - 1 ≤ 0),
      max_eq_right (by linarith : P y + P z - 1 ≤ 0)]
    split <;> linarith [mono a, mono c, mono e, le_max_left (P x + P y + P z - 1) 0]
  rw [if_neg h, sub_zero]
  split
  · exact g.1
  · rename_i out
    by_contra! hp
    obtain ⟨a,b,c⟩ := g.2 hp
    exact out ⟨imp _ _ a, imp _ _ b, imp _ _ c⟩

theorem negative {t M : ℝ} (ht : 9 * √2 / 2 ≤ t)
    (upper : M ≤ exp (9*t^2/4) * (4 - (exp (t/(3*√2))-1)^3 / 10)) : M < 0 := by
  have h : 3/2 ≤ t/(3*√2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have big : 443/100 ≤ exp (t/(3*√2)) := calc
    _ ≤ (1 + (3/2)/128 : ℝ)^128 := by norm_num
    _ ≤ (exp ((3/2)/128))^128 := by
      apply pow_le_pow_left₀ (by norm_num)
      rw [add_comm]
      exact add_one_le_exp _
    _ ≤ _ := by rw [← exp_nat_mul]; apply exp_le_exp.mpr; norm_num; linarith
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 343/100)
    (show 343/100 ≤ exp (t/(3*√2))-1 by linarith) 3
  exact upper.trans_lt (mul_neg_of_pos_of_neg (exp_pos _) (by linarith))

#print axioms meet_loss
#print axioms global
#print axioms envelope
#print axioms negative
end GaussianNoise.Cone
