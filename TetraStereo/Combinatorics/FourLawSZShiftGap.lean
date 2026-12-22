import TetraStereo.Combinatorics.FourLawSZShiftNewton

namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)}

def refl (X : Finset (ZMod p)) := X.image Neg.neg

theorem size_refl (X : Finset (ZMod p)) : (refl X).card = X.card :=
  card_image_of_injective _ neg_injective

theorem B_refl (X : Finset (ZMod p)) : B (refl X) = B X := by
  funext n
  unfold B refl
  simp only [sum_image (Function.Injective.injOn neg_injective), neg_sub_neg]
  exact sum_comm

theorem C_refl (X : Finset (ZMod p)) : C (refl X) = -C X := by
  funext n
  unfold C refl
  simp only [Pi.neg_apply, sum_image (Function.Injective.injOn neg_injective), neg_sub_neg,
    ← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem D_refl (X : Finset (ZMod p)) : D (refl X) = D X := by
  funext n
  unfold D refl
  simp only [sum_image (Function.Injective.injOn neg_injective), neg_sub_neg]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem visible_refl (X Y : Finset (ZMod p)) {n : ℕ} (h : Visible X Y n) :
    Visible X (refl Y) n := by
  intro i j he
  rw [h i j he, four_expand, four_expand, B_refl, C_refl, D_refl]
  simp

theorem B_zero (X : Finset (ZMod p)) :
    B X 0 = (X.card : ZMod p) * (X.card : ZMod p) := by simp [B]

theorem C_zero {X : Finset (ZMod p)} (cent : ∑ a ∈ X, a = 0) : C X 0 = 0 := by
  simp only [C, pow_zero, one_mul]
  calc
    _ = ∑ a ∈ X, (X.card : ZMod p)*a := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_add_distrib, cent, add_zero, sum_const, nsmul_eq_mul]
    _ = 0 := by rw [← mul_sum, cent, mul_zero]

theorem C_odd (two : (2:ZMod p) ≠ 0) (X : Finset (ZMod p)) {i : ℕ} (hi : Odd i) :
    C X i = 0 := by
  have e : C X i = -C X i := by
    unfold C
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [show b-a = -(a-b) by ring, hi.neg_pow]
    ring
  apply (mul_eq_zero.mp (show 2 * C X i = 0 by rw [two_mul];exact eq_neg_iff_add_eq_zero.mp e)).resolve_left two

/-- Common pair moments, orientation, and the hypotheses after centering. -/
structure Aligned (X Y : Finset (ZMod p)) : Prop where
  two : (2:ZMod p) ≠ 0
  size : X.card = Y.card
  bound : 2 * X.card < p
  nonempty : 0 < X.card
  cx : ∑ a ∈ X, a = 0
  cy : ∑ a ∈ Y, a = 0
  pairs : B X = B Y

theorem Aligned.nz (a : Aligned X Y) : (X.card : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro bad
  have := Nat.le_of_dvd a.nonempty bad
  have := a.bound
  omega

theorem Aligned.unit (a : Aligned X Y) : B X 0 ≠ 0 :=
  (B_zero X).symm ▸ mul_ne_zero a.nz a.nz

theorem Aligned.refl (a : Aligned X Y) : Aligned X (Midpoint.refl Y) := by
  refine ⟨a.two, a.size.trans (size_refl Y).symm, a.bound, a.nonempty, a.cx, ?_,
    a.pairs.trans (B_refl Y).symm⟩
  unfold Midpoint.refl
  rw [sum_image (Function.Injective.injOn neg_injective), sum_neg_distrib, a.cy, neg_zero]

theorem Aligned.firstC (a : Aligned X Y) (ne : X ≠ Y) :
    ∃ j < X.card, 2 ≤ j ∧ Even j ∧ Starts (C X-C Y) j := by
  have ex : ∃ n, (C X-C Y) n ≠ 0 := by
    by_contra! h
    apply ne
    exact eq_of_C a.two a.size (by have := a.bound;omega) a.nz a.pairs
      (fun i _ => sub_eq_zero.mp (h i))
  let j := Nat.find ex
  have st : Starts (C X-C Y) j :=
    ⟨fun i hi => not_not.mp (Nat.find_min ex hi), Nat.find_spec ex⟩
  have lt : j < X.card := by
    by_contra! h
    apply ne
    exact eq_of_C a.two a.size (by have := a.bound;omega) a.nz a.pairs
      (fun i hi => sub_eq_zero.mp (st.1 i (lt_of_lt_of_le hi h)))
  have ev : Even j := by
    rcases Nat.even_or_odd j with e|o
    · exact e
    · apply False.elim
      apply st.2
      rw [Pi.sub_apply, C_odd a.two _ o, C_odd a.two _ o, sub_self]
  have n : j ≠ 0 := by
    intro hj
    apply st.2
    rw [hj, Pi.sub_apply, C_zero a.cx, C_zero a.cy, sub_self]
  exact ⟨j,lt, by obtain ⟨m,h⟩ := ev; omega, ev, st⟩

/-- The paper's r,j are one more than the indices u,v used here. -/
structure Gap (X Y : Finset (ZMod p)) (u v : ℕ)  : Prop extends Aligned X Y where
  low : 2 ≤ u
  order : u ≤ v
  high : v < X.card
  evenU : Even u
  evenV : Even v
  plusC : Starts (C X + C Y) u
  minusC : Starts (C X - C Y) v

theorem Aligned.gap (a : Aligned X Y) (ne : X ≠ Y) (nr : X ≠ Midpoint.refl Y) :
    ∃ Z : Finset (ZMod p), (Z = Y ∨ Z = Midpoint.refl Y) ∧ ∃ u v, Gap X Z u v := by
  obtain ⟨j,hj,lj,ej,sj⟩ := a.firstC ne
  obtain ⟨r,hr,lr,er,sr⟩ := a.refl.firstC nr
  by_cases h : r ≤ j
  · rw [C_refl, sub_neg_eq_add] at sr
    exact ⟨Y,Or.inl rfl,r,j, a,lr,h,hj,er,ej,sr,sj⟩
  · refine ⟨Midpoint.refl Y,Or.inr rfl,j,r,a.refl,lj,by omega,hr,ej,er,?_,sr⟩
    rw [C_refl, ← sub_eq_add_neg]
    exact sj

theorem Gap.firstD {u v : ℕ} (g : Gap X Y u v) : Starts (D X-D Y) (u+v) :=
  first g.two g.pairs g.toAligned.unit (by have := g.order;have := g.high;have := g.bound;omega)
    g.plusC g.minusC

assert_kernel_only Aligned.gap
assert_kernel_only Gap.firstD
assert_kernel_only visible_refl

end
end TetraStereo.Four.Midpoint
