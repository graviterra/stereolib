import TetraStereo.Combinatorics.FourLawSeriesCore

namespace TetraStereo.Four.Series
noncomputable section
open Finset PowerSeries
open scoped Polynomial
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K : Type} [Field K]

/-- The exponential generating function through degrees less than p. -/
def jet (s : Finset K) : PowerSeries K :=
  mk fun n => Midpoint.S s n / ((n.factorial : K) * s.card)

variable {p : ℕ} [Fact p.Prime]

theorem nz (n : ℕ) (pos : 0 < n) (lt : n < p) : (n : ZMod p) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt pos lt ((ZMod.natCast_eq_zero_iff n p).mp h)

theorem fact_nz {n : ℕ} (lt : n < p) : (n.factorial : ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff,(Fact.out : p.Prime).dvd_factorial]
  exact not_le.mpr lt

variable {s : Finset (ZMod p)}
theorem jet_coeff (hs : (s.card : ZMod p) ≠ 0) {n : ℕ} (lt : n < p) :
    coeff n (jet s) * n.factorial * s.card = Midpoint.S s n := by
  rw [jet,coeff_mk,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (fact_nz lt) hs)]

theorem jet_zero (hs : (s.card : ZMod p) ≠ 0) : coeff 0 (jet s) = 1 := by
  simp [jet,Midpoint.S_zero,div_self hs]

omit [Fact p.Prime] in
private theorem product_coeff {R α β : Type} [CommRing R] (r : Finset α) (s : Finset β)
    (u : α → R) (v : β → R) (f g : PowerSeries R) (a b : R)
    (hf : ∀ i < p, coeff i f * i.factorial * a = ∑ x ∈ r, u x ^ i)
    (hg : ∀ i < p, coeff i g * i.factorial * b = ∑ y ∈ s, v y ^ i)
    (n : ℕ) (lt : n < p) :
    coeff n (f*g) * n.factorial * (a*b) =
      ∑ x ∈ r, ∑ y ∈ s, (u x + v y)^n := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_mul,sum_mul]
  simp_rw [add_pow]
  conv_rhs => enter [2,x]; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have le : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show (∑ x ∈ r, ∑ y ∈ s, u x ^ i * v y ^ (n-i) * n.choose i) =
        (∑ x ∈ r, u x ^ i) * (∑ y ∈ s, v y ^ (n-i)) * n.choose i by
          simp only [sum_mul,mul_sum]; exact sum_comm,
      ← hf i (by omega),← hg _ (by omega), ← Nat.choose_mul_factorial_mul_factorial le]
  push_cast
  ring

private theorem sample (hs : (s.card : ZMod p) ≠ 0) (x : (ZMod p)[X]) (n : ℕ) (lt : n < p) :
    coeff n (profile x (jet s)) * n.factorial * (s.card : (ZMod p)[X]) =
      ∑ a ∈ s, (x * Polynomial.C a) ^ n := by
  simp only [profile,coeff_rescale,coeff_map,mul_pow,← mul_sum,← Polynomial.C_pow,← map_sum]
  rw [← show Midpoint.S s n = ∑ x ∈ s, x^n from rfl, ← jet_coeff hs lt]
  simp only [map_mul,map_natCast]
  ring

theorem core_pair (hs : (s.card : ZMod p) ≠ 0) (n : ℕ) (lt : n < p) (hz : Midpoint.B s n = 0) :
    core (jet s) n 0 = 0 := by
  let x : (ZMod p)[X] := -(Polynomial.X+1)
  have h := product_coeff s s _ _ _ _ _ _ (sample hs 1) (sample hs x) n lt
  apply_fun Polynomial.constantCoeff at h
  simp only [map_mul,map_natCast,map_sum,map_pow,map_add,map_one,
    x,map_neg,Polynomial.constantCoeff_apply,Polynomial.coeff_C_zero,Polynomial.coeff_X_zero,zero_add,neg_one_mul,one_mul,← sub_eq_add_neg] at h
  rw [← core_coeff]
  rw [← mul_left_inj' (show ((n.factorial : ZMod p) * (s.card*s.card)) ≠ 0 from
    mul_ne_zero (fact_nz lt) (mul_ne_zero hs hs)), ← mul_assoc,h,zero_mul]
  exact hz

def Test (s : Finset K) (n : ℕ) :=
  ∀ i : ℕ, i<n → (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, (a-b)^(n-i)*(c-b)^i) = 0

theorem Test.move {n : ℕ} (t : Test s n) (e : ZMod p) : Test (Midpoint.move s e) n := by
  intro i hi
  have inj : Function.Injective (· + e) := fun _ _ z => add_right_cancel z
  simpa only [Midpoint.move,sum_image inj.injOn,add_sub_add_right_eq_sub] using t i hi

theorem Test.top {n : ℕ} (t : Test s n) (hn : 0 < n) :
    ∀ i ≤ n, (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, (a-b)^(n-i)*(c-b)^i) = 0 := by
  intro i hi
  rcases hi.eq_or_lt with h|h
  · subst i
    have h0 := t 0 hn
    simp only [Nat.sub_zero,Nat.sub_self,pow_zero,mul_one,one_mul] at h0 ⊢
    conv_lhs at h0 => rw [sum_comm]; enter [2,b]; rw [sum_comm]
    rw [sum_comm]
    exact h0
  exact t i h

theorem test_triple (hs : (s.card : ZMod p) ≠ 0) (n : ℕ) (hn : 0 < n) (lt : n < p)
    (t : Test s n) : coeff n (triple (jet s)) = 0 := by
  let x : (ZMod p)[X] := -(Polynomial.X+1)
  have pair := product_coeff s s _ _ _ _ _ _ (sample hs 1) (sample hs x)
  simp_rw [← sum_product'] at pair
  have full := product_coeff s (s ×ˢ s) _ _ _ _ _ _ (sample hs Polynomial.X) pair n lt
  let w := (s.card : (ZMod p)[X])
  have wn : w ≠ 0 := by
    unfold w
    rw [← map_natCast Polynomial.C]
    exact Polynomial.C_ne_zero.mpr hs
  have fn : (n.factorial : (ZMod p)[X]) ≠ 0 := by
    rw [← map_natCast Polynomial.C]
    exact Polynomial.C_ne_zero.mpr (fact_nz lt)
  rw [← mul_left_inj' (mul_ne_zero fn (mul_ne_zero wn (mul_ne_zero wn wn))),← mul_assoc,zero_mul]
  unfold triple
  rw [full]
  simp only [sum_product]
  have form (a b c : ZMod p) :
      Polynomial.X * Polynomial.C c + (1 * Polynomial.C a + x * Polynomial.C b) =
      Polynomial.C (c-b) * Polynomial.X + Polynomial.C (a-b) := by
    unfold x
    simp only [map_sub]
    ring
  simp_rw [form,add_pow]
  conv_lhs => enter [2,c,2,a]; rw [sum_comm]
  conv_lhs => enter [2,c]; rw [sum_comm]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have tc := congrArg (Polynomial.C : ZMod p →+* (ZMod p)[X]) (t.top hn i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [show (∑ c ∈ s, ∑ a ∈ s, ∑ b ∈ s, (Polynomial.C (c-b) * Polynomial.X)^i *
      Polynomial.C (a-b)^(n-i) * (n.choose i : (ZMod p)[X])) =
      Polynomial.C (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, (a-b)^(n-i)*(c-b)^i) *
        Polynomial.X^i * (n.choose i : (ZMod p)[X]) by
      simp only [map_sum,map_mul,map_pow,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      ring,tc,map_zero,zero_mul,zero_mul]

theorem jet_clean (hs : (s.card : ZMod p) ≠ 0)
    (pair : ∀ n, 0 < n → n < p → Ban n → Midpoint.B s n = 0)
    (test : ∀ n, 0 < n → n < p → OddBan n → Test s n) (e : ZMod p) :
    Clean p (jet (Midpoint.move s e)) := by
  have hm : ((Midpoint.move s e).card : ZMod p) ≠ 0 := by rwa [Midpoint.move_size]
  refine ⟨jet_zero hm,?_,?_⟩
  · intro n lt bn
    apply core_pair hm n lt
    rw [Midpoint.move_B]
    exact pair n (by unfold Ban at bn; omega) lt bn
  · intro n lt bn
    have hn : 0 < n := by unfold OddBan at bn; omega
    exact test_triple hm n hn lt ((test n hn lt bn).move e)


end
end TetraStereo.Four.Series
