import TetraStereo.Combinatorics.FourLawSZShiftGap

/-! Weighted triple tests for twelve-site reconstruction.
Only the even outputs obtained from two detected odd inputs are needed. -/

namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)}

def H (X : Finset (ZMod p)) (i : ℕ) : ZMod p :=
  ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, (a-b)^i*(a+b-2*c)

def J (X : Finset (ZMod p)) (i : ℕ) : ZMod p :=
  ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, (a-b)^i*(a+b-2*c)^2

def TripleTest (X Y : Finset (ZMod p)) : Prop :=
  ∀ i j, Even i → Even j → 2 ≤ i → 2 ≤ j → i < X.card → j < X.card →
    (H X i ≠ 0 ∨ H Y i ≠ 0) → (H X j ≠ 0 ∨ H Y j ≠ 0) → J X (i+j) = J Y (i+j)

theorem H_eq (cx : ∑ a ∈ X, a = 0) (i : ℕ) : H X i = X.card*C X i := by
  unfold H C
  simp only [mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, cx, sum_const, nsmul_eq_mul]
  ring

theorem J_eq (cx : ∑ a ∈ X, a = 0) (i : ℕ) :
    J X i = X.card*D X i + B X i * (4 * S X 2) := by
  unfold J D B
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have term (c : ZMod p) :
      (a+b-2*c)^2 = (a+b)^2 - (4*(a+b))*c + 4*c^2 := by ring
  rw [← mul_sum]
  have cen : (∑ c ∈ X, 4*(a+b)*c) = 0 := by rw [← mul_sum, cx, mul_zero]
  simp only [term, sum_add_distrib, sum_sub_distrib, cen, ← mul_sum, sum_const, nsmul_eq_mul, S]
  ring

theorem B_two (cx : ∑ a ∈ X, a = 0) :
    B X 2 = 2 * X.card * S X 2 := by
  unfold B
  have term (a b : ZMod p) : (a-b)^2 = a^2 - (2*a)*b + b^2 := by ring
  have row (a : ZMod p) :
      (∑ b ∈ X, (a-b)^2) = X.card*a^2 + S X 2 := by
    have cen : (∑ b ∈ X, 2*a*b) = 0 := by rw [← mul_sum, cx, mul_zero]
    simp only [term, sum_add_distrib, sum_sub_distrib, cen, sum_const, nsmul_eq_mul, S, sub_zero]
  simp only [row, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, S]
  ring

theorem Aligned.J_imp_D (a : Aligned X Y) (i : ℕ) (e : J X i = J Y i) :
    D X i = D Y i := by
  have b := congrFun a.pairs 2
  rw [B_two a.cx, B_two a.cy, ← a.size] at b
  have s := mul_left_cancel₀ (mul_ne_zero a.two a.nz) b
  rw [J_eq a.cx,J_eq a.cy,← a.size,s,a.pairs] at e
  exact mul_left_cancel₀ a.nz (add_right_cancel e)

theorem Aligned.nonzero_H (a : Aligned X Y) (i : ℕ)
    (nz : C X i ≠ 0 ∨ C Y i ≠ 0) : H X i ≠ 0 ∨ H Y i ≠ 0 := by
  rw [H_eq a.cx, H_eq a.cy, ← a.size]
  exact nz.imp (mul_ne_zero a.nz) (mul_ne_zero a.nz)

/-- The obstruction witnessed by two odd triple degrees and their even sum.
The full degrees are i+1, j+1, and i+j+2 respectively. -/
theorem triple_witness (a : Aligned X Y) (ne : X ≠ Y) (nr : X ≠ refl Y) :
    ∃ i j, Even i ∧ Even j ∧ 2 ≤ i ∧ 2 ≤ j ∧ i < X.card ∧ j < X.card ∧
      (H X i ≠ 0 ∨ H Y i ≠ 0) ∧ (H X j ≠ 0 ∨ H Y j ≠ 0) ∧ J X (i+j) ≠ J Y (i+j) := by
  obtain ⟨i,hi,li,ei,si⟩ := a.refl.firstC nr
  obtain ⟨j,hj,lj,ej,sj⟩ := a.firstC ne
  rw [C_refl, sub_neg_eq_add] at si
  refine ⟨i,j,ei,ej,li,lj,hi,hj,a.nonzero_H _ ?_,a.nonzero_H _ ?_,?_⟩
  · by_contra! h
    apply si.2
    rw [Pi.add_apply,h.1,h.2,add_zero]
  · by_contra! h
    apply sj.2
    rw [Pi.sub_apply,h.1,h.2,sub_zero]
  · intro e
    have t := first a.two a.pairs a.unit (by have := a.bound;omega : i+j < p) si sj
    exact t.2 (sub_eq_zero.mpr (a.J_imp_D _ e))

theorem by_triples (a : Aligned X Y) (h : TripleTest X Y) : X = Y ∨ X = refl Y := by
  by_contra! bad
  obtain ⟨i,j,ei,ej,li,lj,hi,hj,ui,uj,neq⟩ := triple_witness a bad.1 bad.2
  exact neq (h i j ei ej li lj hi hj ui uj)

assert_kernel_only triple_witness
assert_kernel_only by_triples

def move (X : Finset (ZMod p)) (a : ZMod p) := X.image (· + a)

theorem move_size (X : Finset (ZMod p)) (a : ZMod p) : (move X a).card = X.card :=
  card_image_of_injective _ (fun _ _ e => add_right_cancel e)

theorem move_B (X : Finset (ZMod p)) (a : ZMod p) : B (move X a) = B X := by
  funext i
  have inj : Function.Injective (· + a) := fun _ _ e => add_right_cancel e
  simp only [B,move,sum_image inj.injOn,add_sub_add_right_eq_sub]

theorem move_H (X : Finset (ZMod p)) (a : ZMod p) : H (move X a) = H X := by
  funext i
  have inj : Function.Injective (· + a) := fun _ _ e => add_right_cancel e
  have tr (x y z : ZMod p) : x+a+(y+a)-2*(z+a) = x+y-2*z := by ring
  simp only [H,move,sum_image inj.injOn,add_sub_add_right_eq_sub,tr]

theorem move_J (X : Finset (ZMod p)) (a : ZMod p) : J (move X a) = J X := by
  funext i
  have inj : Function.Injective (· + a) := fun _ _ e => add_right_cancel e
  have tr (x y z : ZMod p) : x+a+(y+a)-2*(z+a) = x+y-2*z := by ring
  simp only [J,move,sum_image inj.injOn,add_sub_add_right_eq_sub,tr]

theorem move_center {X : Finset (ZMod p)} (lt : X.card < p) (pos : 0 < X.card) :
    ∃ a, ∑ x ∈ move X a, x = 0 := by
  have nz : (X.card : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => lt.not_ge (Nat.le_of_dvd pos h)
  let a := -(∑ x ∈ X, x) / X.card
  have inj : Function.Injective (· + a) := fun _ _ e => add_right_cancel e
  refine ⟨a, ?_⟩
  rw [move,sum_image inj.injOn,sum_add_distrib,sum_const,nsmul_eq_mul]
  unfold a
  rw [mul_div_cancel₀ _ nz,add_neg_cancel]

theorem by_triples_uncentered (two : (2:ZMod p) ≠ 0) (size : X.card = Y.card)
    (bound : 2*X.card < p) (pos : 0 < X.card) (pair : B X = B Y) (h : TripleTest X Y) :
    (∃ a, X = Y.image (· + a)) ∨ ∃ a, X = Y.image (fun y => a-y) := by
  obtain ⟨a,ca⟩ := move_center (X := X) (by omega) pos
  obtain ⟨b,cb⟩ := move_center (X := Y) (by omega) (by omega)
  have al : Aligned (move X a) (move Y b) :=
    ⟨two, by rw [move_size,move_size,size], by rwa [move_size], by rwa [move_size], ca, cb,
      by rw [move_B,move_B,pair]⟩
  have test : TripleTest (move X a) (move Y b) := by
    unfold TripleTest
    rw [move_H,move_H,move_J,move_J,move_size]
    exact h
  have undo : (move X a).image (· - a) = X := by
    rw [move,image_image]
    simp [Function.comp_def]
  have result := by_triples al test
  rcases result with e|e
  · left
    refine ⟨b-a,?_⟩
    rw [e,move,image_image] at undo
    rw [← undo]
    exact congrArg (fun f => Y.image f) (funext fun y => by simp only [Function.comp_apply];ring)
  · right
    refine ⟨-b-a,?_⟩
    rw [e,refl,move,image_image,image_image] at undo
    rw [← undo]
    exact congrArg (fun f => Y.image f) (funext fun y => by simp only [Function.comp_apply];ring)

assert_kernel_only by_triples_uncentered
#print axioms by_triples_uncentered

end
end TetraStereo.Four.Midpoint
