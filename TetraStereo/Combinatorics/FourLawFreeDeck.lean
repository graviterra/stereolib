import TetraStereo.Combinatorics.FourLawFreeProducts

/-! A six-offset tie determines the centered multiplicative three-deck when
a scalar symmetry of the reference has order h ≥ 2 with h⁴ ≥ p-1.
Repeated and zero positions are allowed. -/

namespace TetraStereo.Four.Midpoint.Free
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)}

def bit (X : Finset (ZMod p)) (t : ZMod p) := if t ∈ X then (1 : ZMod p) else 0

theorem bit_formula (X : Finset (ZMod p)) (t : ZMod p) :
    bit X t = (X.card : ZMod p) - ∑ a ∈ X, (a-t)^(p-1) := by
  have e : (X.card : ZMod p) = ∑ _a ∈ X, (1:ZMod p) := by simp
  rw [e,← sum_sub_distrib]
  symm
  calc
    _ = ∑ a ∈ X, if a = t then (1:ZMod p) else 0 := by
      apply sum_congr rfl
      intro a _
      by_cases z : a = t
      · have h := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
        simp [z,zero_pow h.ne']
      rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr z),if_neg z,sub_self]
    _ = _ := by simp [bit]

theorem center (cen : Centered X Y) (f : First X Y) : 0 ∈ X ↔ 0 ∈ Y := by
  have e : bit X 0 = bit Y 0 := by
    simp only [bit_formula,sub_zero,cen.size]
    rw [show (∑ a ∈ X, a^(p-1)) = S X (p-1) from rfl, f.top cen]
    rfl
  by_cases a : 0 ∈ X <;> by_cases b : 0 ∈ Y <;> simp_all [bit]

def coeff (a : ZMod p) (i : ℕ) : ZMod p :=
  (if i=0 then 1 else 0) - a^(p-1-i) * alt p (p-1) i

theorem expansion (X : Finset (ZMod p)) (a : ZMod p) (d : (ZMod p)ˣ) :
    bit X (d.val*a) = ∑ i ∈ range p, S X i * coeff a i * d.val^(p-1-i) := by
  have lt := Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos
  rw [bit_formula,translated _ _ lt]
  simp only [coeff,mul_sub,sub_mul,sum_sub_distrib]
  congr 1
  · simp [mul_ite,ite_mul,(Fact.out : p.Prime).pos,S_zero,
      ZMod.pow_card_sub_one_eq_one d.ne_zero]
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_pow]
    ring

theorem products (cen : Centered X Y) (f : First X Y)
    (g : ∀ x y, x<p → y<p → gap X Y x y = 0)
    {i j k : ℕ} (hi : i<p) (hj : j<p) (hk : k<p) (dvd : p-1 ∣ i+j+k) :
    S X i * S X j * S X k = S Y i * S Y j * S Y k := by
  obtain ⟨m,hm⟩ := dvd
  have lt := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have le : m ≤ 3 := Nat.le_of_mul_le_mul_left (by omega) lt
  rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 by omega) with rfl|rfl|rfl|rfl
  · simp [show i=0 by omega,show j=0 by omega,show k=0 by omega,S_zero,cen.size]
  · exact f i j k (by omega)
  · have e := sub_eq_zero.mp (g i j hi hj)
    rwa [prod2,prod2,show 2*(p-1)-(i+j)=k by omega] at e
  · rw [show i=p-1 by omega,show j=p-1 by omega,show k=p-1 by omega,f.top cen]

omit [Fact p.Prime] in
private theorem sum_three (f g h : ℕ → ZMod p) :
    (∑ i ∈ range p, f i)*(∑ j ∈ range p, g j)*(∑ k ∈ range p, h k) =
    ∑ i ∈ range p, ∑ j ∈ range p, ∑ k ∈ range p, f i * g j * h k := by
  rw [sum_mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul_sum]

def count (X : Finset (ZMod p)) (a b c : ZMod p) : ℕ :=
  (univ.filter fun d : (ZMod p)ˣ =>
    d.val*a ∈ X ∧ d.val*b ∈ X ∧ d.val*c ∈ X).card

theorem count_lt (X : Finset (ZMod p)) (a b c : ZMod p) : count X a b c < p := by
  refine lt_of_le_of_lt (card_le_univ _) ?_
  rw [Fintype.card_units,ZMod.card]
  exact Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos

theorem count_formula (X : Finset (ZMod p)) (a b c : ZMod p) :
    (count X a b c : ZMod p) =
      ∑ i ∈ range p, ∑ j ∈ range p, ∑ k ∈ range p,
        S X i * S X j * S X k * (coeff a i * coeff b j * coeff c k) *
        (∑ d : (ZMod p)ˣ, d.val^((p-1-i)+(p-1-j)+(p-1-k))) := by
  have e : (count X a b c : ZMod p) =
      ∑ d : (ZMod p)ˣ, bit X (d.val*a)*bit X (d.val*b)*bit X (d.val*c) := by
    rw [count,← sum_boole]
    refine sum_congr rfl fun d _ => ?_
    simp only [bit,ite_mul,mul_ite]
    split_ifs <;> simp_all
  rw [e]
  simp only [expansion,sum_three]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [pow_add,pow_add]
  ring

theorem counts (cen : Centered X Y) (f : First X Y)
    (g : ∀ x y, x<p → y<p → gap X Y x y = 0) (a b c : ZMod p) :
    count X a b c = count Y a b c := by
  apply small_cast (count_lt X a b c) (count_lt Y a b c)
  rw [count_formula,count_formula]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [mem_range] at hi hj hk
  rw [FiniteField.sum_pow_units,ZMod.card]
  split
  · next h =>
    have d : p-1 ∣ i+j+k := by
      have e := Nat.dvd_sub (dvd_mul_left (p-1) 3) h
      rwa [show 3*(p-1)-((p-1-i)+(p-1-j)+(p-1-k)) = i+j+k by omega] at e
    rw [products cen f g hi hj hk d]
  · rw [mul_zero,mul_zero]

/-- A symmetry of the centered reference alone suffices. The conclusion
counts each nonzero multiplier once over the integers. -/
theorem deck (tie : SixCounts X Y) (cen : Centered X Y) (u : ZMod p)
    (nu : u ≠ 0) (sym : dilate u X = X) (h : 2 ≤ orderOf u) (bound : p-1 ≤ (orderOf u)^4) :
    dilate u Y = Y ∧ (0 ∈ X ↔ 0 ∈ Y) ∧ ∀ a b c : ZMod p,
      (univ.filter fun d : (ZMod p)ˣ => d.val*a ∈ X ∧ d.val*b ∈ X ∧ d.val*c ∈ X).card =
      (univ.filter fun d : (ZMod p)ˣ => d.val*a ∈ Y ∧ d.val*b ∈ Y ∧ d.val*c ∈ Y).card := by
  obtain ⟨f,g⟩ := diagonals tie cen nu sym h bound
  exact ⟨(tie.stabilizer nu cen.cx cen.cy).mp sym,center cen f,counts cen f g⟩

assert_kernel_only deck
#print axioms deck
end
end TetraStereo.Four.Midpoint.Free
