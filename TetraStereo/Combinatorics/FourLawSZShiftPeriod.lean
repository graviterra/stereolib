import TetraStereo.Combinatorics.FourLawSZShiftOrbit
import Mathlib.FieldTheory.Finite.Basic

/-! Multiplicative periods of the integer pair table are detected exactly by
prime-field pair moments. A point indicator in degree p−1 gives inversion. -/
namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)}

theorem moment_injective {f g : ZMod p → ZMod p}
    (same : ∀ i < p, (∑ d, d^i*f d) = ∑ d, d^i*g d) : f = g := by
  funext a
  have pos : 0 < p-1 := by have := (Fact.out (p := p.Prime)).two_le;omega
  have read (w : ZMod p → ZMod p) :
      (∑ d, d^0*w d) - ∑ d, (d-a)^(p-1)*w d = w a := by
    rw [← sum_sub_distrib,sum_eq_single_of_mem a (mem_univ _)]
    · simp [zero_pow pos.ne']
    · intro d _ h
      rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h),pow_zero,sub_self]
  have expand (w : ZMod p → ZMod p) :
      (∑ d, (d-a)^(p-1)*w d) = ∑ i ∈ range p,
        (∑ d, d^i*w d)*(-a)^(p-1-i)*(p-1).choose i := by
    simp only [sub_eq_add_neg,add_pow,show p-1+1=p by omega,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun d _ => ?_
    ring
  rw [← read f,← read g,same 0 (by omega),expand,expand]
  refine congrArg (_ - ·) (sum_congr rfl fun i hi => ?_)
  rw [same i (mem_range.mp hi)]

theorem pairs_card (X : Finset (ZMod p)) (d : ZMod p) :
    pairs X d = ((X.filter fun b => b+d ∈ X).card : ℤ) := by
  have inside : pairs X d = ∑ b ∈ X, tick X (b+d) := by
    have eq : X = univ.filter (fun x => x ∈ X) := by ext;simp
    conv_rhs => enter [1];rw [eq]
    rw [sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ X <;> simp [tick,hb]
  rw [inside]
  simp only [tick,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem pairs_cast_injective (hx : X.card < p) (hy : Y.card < p) {d e : ZMod p}
    (eq : (pairs X d : ZMod p) = (pairs Y e : ZMod p)) : pairs X d = pairs Y e := by
  rw [pairs_card,pairs_card] at eq ⊢
  rw [Int.cast_natCast,Int.cast_natCast] at eq
  have h := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (card_filter_le _ _) hx),
    ZMod.val_natCast_of_lt (lt_of_le_of_lt (card_filter_le _ _) hy)] at h
  rw [h]

theorem pairs_of_B (hx : X.card < p) (hy : Y.card < p)
    (same : ∀ i < p, B X i = B Y i) : pairs X = pairs Y := by
  have h := moment_injective (f := fun d => (pairs X d : ZMod p))
    (g := fun d => (pairs Y d : ZMod p))
    (fun i hi => by rw [← B_orbit,← B_orbit,same i hi])
  exact funext fun _ => pairs_cast_injective hx hy (congrFun h _)

theorem period_of_B (lt : X.card < p) {t : ZMod p} (nt : t ≠ 0)
    (fixed : ∀ i < p-1, B X i ≠ 0 → t^i = 1) :
    ∀ d, pairs X (t*d) = pairs X d := by
  have h : (fun d => (pairs X (t*d) : ZMod p)) = (fun d => (pairs X d : ZMod p)) := by
    apply moment_injective
    intro i hi
    have eq : t^i * B X i = B X i := by
      by_cases b : B X i = 0
      · rw [b,mul_zero]
      by_cases top : i = p-1
      · rw [top,ZMod.pow_card_sub_one_eq_one nt,one_mul]
      rw [fixed i (by omega) b,one_mul]
    rw [← B_orbit]
    apply mul_left_cancel₀ (pow_ne_zero i nt)
    rw [eq,B_orbit,mul_sum]
    simpa only [Equiv.mulLeft₀_apply,mul_pow,mul_assoc] using
      Equiv.sum_comp (Equiv.mulLeft₀ t nt) (fun d => d^i*(pairs X d : ZMod p))
  exact fun d => pairs_cast_injective lt lt (congrFun h d)

theorem period_witness_bounded (lt : X.card < p) {t : ZMod p} (nt : t ≠ 0)
    (h : ∃ d, pairs X (t*d) ≠ pairs X d) :
    ∃ i < p-1, B X i ≠ 0 ∧ t^i ≠ 1 := by
  by_contra! bad
  obtain ⟨d,ne⟩ := h
  exact ne (period_of_B lt nt bad d)

theorem period_witness (lt : X.card < p) {t : ZMod p} (nt : t ≠ 0)
    (h : ∃ d, pairs X (t*d) ≠ pairs X d) : ∃ i : ℕ, B X i ≠ 0 ∧ t^i ≠ 1 := by
  obtain ⟨i,_,e⟩ := period_witness_bounded lt nt h
  exact ⟨i,e⟩

/-- A period forces every occupied degree to be a multiple of its order. -/
theorem fixed_of_period {s : ZMod p} (ns : s ≠ 0)
    (period : ∀ d, pairs X (s*d) = pairs X d) (i : ℕ) (hi : B X i ≠ 0) :
    s^i = 1 := by
  apply mul_right_cancel₀ hi
  rw [one_mul,B_orbit,mul_sum]
  simpa only [Equiv.mulLeft₀_apply,mul_pow,mul_assoc,period] using
    Equiv.sum_comp (Equiv.mulLeft₀ s ns) (fun d => d^i*(pairs X d : ZMod p))

theorem pair_period_iff (lt : X.card < p) {s : ZMod p} (ns : s ≠ 0) :
    (∀ d, pairs X (s*d) = pairs X d) ↔
    ∀ i < p-1, B X i ≠ 0 → orderOf s ∣ i := by
  constructor
  · intro h i _ hi
    exact orderOf_dvd_iff_pow_eq_one.mpr (fixed_of_period ns h i hi)
  · intro h
    exact period_of_B lt ns (fun i b hi => orderOf_dvd_iff_pow_eq_one.mp (h i b hi))

/-- In the prime-power case m = 2h and ℓ is the quotient prime. Once the
generator layer is visible, a *single* occupied shift reaches it from every
multiple of mℓ, including unreduced degrees. This argument needs no primality
of ℓ. -/
theorem period_layer_shift (lt : X.card < p) {s t : ZMod p} (ns : s ≠ 0) (nt : t ≠ 0)
    {m ℓ : ℕ} (os : orderOf s = m) (ot : orderOf t = m*ℓ)
    (period : ∀ d, pairs X (s*d) = pairs X d)
    (broken : ∃ d, pairs X (t*d) ≠ pairs X d)
    {P : ℕ → Prop} (layer : ∀ j, m ∣ j → ¬ m*ℓ ∣ j → P j) :
    ∃ i, 0 < i ∧ i < p-1 ∧ B X i ≠ 0 ∧ m ∣ i ∧ ¬ m*ℓ ∣ i ∧
      ∀ n, m*ℓ ∣ n → P (n+i) := by
  obtain ⟨i,hi,bi,bad⟩ := period_witness_bounded lt nt broken
  have di := (pair_period_iff lt ns).mp period i hi bi
  rw [os] at di
  have nd : ¬ m*ℓ ∣ i := by rwa [← ot,orderOf_dvd_iff_pow_eq_one]
  have pos : 0 < i := Nat.pos_of_ne_zero (fun e => nd (e.symm ▸ dvd_zero _))
  refine ⟨i,pos,hi,bi,di,nd,?_⟩
  intro n hn
  exact layer (n+i) (dvd_add (dvd_trans (dvd_mul_right _ _) hn) di)
    (fun h => nd ((Nat.dvd_add_right hn).mp h))

assert_kernel_only pair_period_iff
assert_kernel_only period_layer_shift
#print axioms period_layer_shift

assert_kernel_only pairs_of_B
assert_kernel_only period_of_B
assert_kernel_only period_witness_bounded
assert_kernel_only period_witness
#print axioms period_witness

end
end TetraStereo.Four.Midpoint
