import TetraStereo.Combinatorics.FourLawSZShiftFinal
import TetraStereo.Combinatorics.FourLawSZShiftTriples
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Scalar stabilizers are read directly from six counts. Squared integer
distances of registered triple tables transfer. The final identification uses
the power-sum criterion over the prime field, with no Fourier assumption. -/

namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)} {u v : ZMod p}

def reg (X : Finset (ZMod p)) (t : ZMod p × ZMod p) : ℤ :=
  ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, if t = (a-b,c-b) then 1 else 0

theorem reg_test {R : Type*} [CommRing R] (X : Finset (ZMod p))
    (f : ZMod p × ZMod p → R) :
    (∑ t, (reg X t : R) * f t) = ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, f (a-b,c-b) := by
  simp only [reg,Int.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  simp [ite_mul]

theorem reg_move (X : Finset (ZMod p)) (t : ZMod p) : reg (move X t) = reg X := by
  have inj : Function.Injective (· + t) := fun _ _ e => add_right_cancel e
  funext z
  simp only [reg,move,sum_image inj.injOn,add_sub_add_right_eq_sub]

theorem eq_of_reg (two : (2 : ZMod p) ≠ 0) (small : X.card < p) (pos : 0 < X.card)
    (size : X.card = Y.card) (cx : ∑ x ∈ X, x = 0) (cy : ∑ x ∈ Y, x = 0)
    (e : reg X = reg Y) : X = Y := by
  have nz : (X.card : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => small.not_ge (Nat.le_of_dvd pos h)
  have test (f : ZMod p × ZMod p → ZMod p) :
      (∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, f (a-b,c-b)) =
      (∑ a ∈ Y, ∑ b ∈ Y, ∑ c ∈ Y, f (a-b,c-b)) := by
    rw [← reg_test, ← reg_test, e]
  apply eq_of_C two size small nz
  · funext n
    have h := test (fun z => z.1^n)
    simp only [sum_const,nsmul_eq_mul,← mul_sum,← size] at h
    exact mul_left_cancel₀ nz h
  · intro n _
    have h := test (fun z => z.1^n*(z.1-2*z.2))
    have key (a b c : ZMod p) : a-b-2*(c-b) = a+b-2*c := by ring
    simp only [key] at h
    change H X n = H Y n at h
    rw [H_eq cx,H_eq cy,← size] at h
    exact mul_left_cancel₀ nz h

theorem translate_of_reg (two : (2 : ZMod p) ≠ 0) (small : X.card < p) (pos : 0 < X.card)
    (size : X.card = Y.card) (e : reg X = reg Y) : ∃ t, X = move Y t := by
  obtain ⟨a,ca⟩ := move_center small pos
  obtain ⟨b,cb⟩ := move_center (X := Y) (by omega) (by omega)
  have h := eq_of_reg two (X := move X a) (Y := move Y b)
    (by rwa [move_size]) (by rwa [move_size]) (by rw [move_size,move_size,size]) ca cb
    (by rw [reg_move,reg_move,e])
  have undo : (move X a).image (· - a) = X := by
    rw [move,image_image]
    simp [Function.comp_def]
  refine ⟨b-a,?_⟩
  rw [h,move,image_image] at undo
  rw [← undo]
  exact congrArg (fun f => Y.image f) (funext fun y => by simp only [Function.comp_apply];ring)

def overlap (X Y : Finset (ZMod p)) : ℤ := ∑ t, reg X t * reg Y t

theorem overlap_expand (X Y : Finset (ZMod p)) :
    overlap X Y = ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, ∑ d ∈ Y, ∑ e ∈ Y, ∑ f ∈ Y,
      if (a-b,c-b) = (d-e,f-e) then (1:ℤ) else 0 := by
  simpa only [Int.cast_id,overlap,reg] using reg_test X (reg Y)

theorem SixCounts.overlap (h : SixCounts X Y) (hu : u ≠ 0) (hv : v ≠ 0) :
    Midpoint.overlap (dilate u X) (dilate v X) =
    Midpoint.overlap (dilate u Y) (dilate v Y) := by
  let W (z : Six (ZMod p)) : ℤ :=
    if (u*(z.1.1-z.1.2),u*(z.2.1.1-z.1.2)) =
       (v*(z.2.1.2-z.2.2.1),v*(z.2.2.2-z.2.2.1)) then 1 else 0
  have weight (s w : ZMod p) (hw : w ≠ 0) (z : Six (ZMod p)) :
      W (act s w z) = W z := by
    have cancel (x y : ZMod p) : x*w = y*w ↔ x = y :=
      ⟨mul_right_cancel₀ hw, fun e => congrArg (· * w) e⟩
    simp only [W,act,add_sub_add_left_eq_sub,← sub_mul,← mul_assoc,Prod.mk.injEq,cancel]
  have inj (a : ZMod p) (ha : a ≠ 0) : Function.Injective (a * ·) :=
    fun _ _ he => mul_left_cancel₀ ha he
  have prod (Z : Finset (ZMod p)) :
      (∑ z ∈ tuples Z, W z) = Midpoint.overlap (dilate u Z) (dilate v Z) := by
    simp only [tuples,sum_product,W,overlap_expand,dilate,sum_image (inj u hu).injOn,
      sum_image (inj v hv).injOn,← mul_sub]
  have t := h.data W weight
  rwa [prod,prod] at t

def cost (X : Finset (ZMod p)) (u : ZMod p) : ℤ :=
  ∑ t, (reg X t - reg (dilate u X) t)^2

theorem cost_expansion (X : Finset (ZMod p)) (u : ZMod p) :
    cost X u = overlap X X - 2 * overlap X (dilate u X) +
      overlap (dilate u X) (dilate u X) := by
  simp only [cost,overlap,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  ring

theorem SixCounts.cost_eq (h : SixCounts X Y) (hu : u ≠ 0) : cost X u = cost Y u := by
  have one (Z : Finset (ZMod p)) : dilate 1 Z = Z := by simp [dilate]
  have a := h.overlap one_ne_zero one_ne_zero
  have b := h.overlap one_ne_zero hu
  rw [one,one] at a b
  rw [cost_expansion,cost_expansion,a,b,h.overlap hu hu]

theorem cost_zero : cost X u = 0 ↔ reg X = reg (dilate u X) := by
  constructor
  · intro h
    funext t
    have e := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h t (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  · intro e
    simp [cost,e]

theorem size_dilate (X : Finset (ZMod p)) (hu : u ≠ 0) : (dilate u X).card = X.card :=
  card_image_of_injective _ (fun _ _ e => mul_left_cancel₀ hu e)

theorem centered_dilate (hu : u ≠ 0) (cx : ∑ x ∈ X, x = 0) :
    ∑ x ∈ dilate u X, x = 0 := by
  have inj : Function.Injective (u * ·) := fun _ _ e => mul_left_cancel₀ hu e
  rw [dilate,sum_image inj.injOn,← mul_sum,cx,mul_zero]

/-- The only exceptions to the direct power-sum test are automatic stabilizers. -/
theorem regular_or_fixed (X : Finset (ZMod p)) (hu : u ≠ 0) :
    ((2:ZMod p) ≠ 0 ∧ X.card < p ∧ 0 < X.card) ∨ dilate u X = X := by
  by_cases fixed : dilate u X = X
  · exact Or.inr fixed
  left
  refine ⟨?_,?_,?_⟩
  · intro bad
    rw [← Nat.cast_two, ZMod.natCast_eq_zero_iff] at bad
    have h := Nat.le_of_dvd (by decide) bad
    have low := (Fact.out (p := p.Prime)).two_le
    have e := ZMod.pow_card_sub_one_eq_one hu
    rw [show p-1 = 1 by omega, pow_one] at e
    exact fixed (by simp [e,dilate])
  · by_contra! bad
    have le := card_le_univ X
    rw [ZMod.card] at le
    have full := X.eq_univ_of_card (by rw [ZMod.card];omega)
    exact fixed (((dilate u X).eq_univ_of_card (by rw [size_dilate X hu,ZMod.card];omega)).trans
      full.symm)
  · by_contra! bad
    have h : X = ∅ := card_eq_zero.mp (by omega)
    exact fixed (by simp [h,dilate])

theorem cost_affine (hu : u ≠ 0) :
    cost X u = 0 ↔ ∃ t, X = move (dilate u X) t := by
  rw [cost_zero]
  constructor
  · intro e
    rcases regular_or_fixed X hu with ⟨two,small,pos⟩|fixed
    · exact translate_of_reg two small pos (size_dilate X hu).symm e
    · exact ⟨0, by simp [fixed,move]⟩
  · rintro ⟨t,ht⟩
    exact (congrArg reg ht).trans (reg_move _ _)

theorem cost_centered (hu : u ≠ 0) (cx : ∑ x ∈ X, x = 0) :
    cost X u = 0 ↔ dilate u X = X := by
  rw [cost_zero]
  constructor
  · intro e
    rcases regular_or_fixed X hu with ⟨two,small,pos⟩|fixed
    · exact (eq_of_reg two small pos (size_dilate X hu).symm cx (centered_dilate hu cx) e).symm
    · exact fixed
  · exact fun h => congrArg reg h.symm

/-- Uncentered version, including the empty and full sets and p = 2. -/
theorem SixCounts.affine_stabilizer (h : SixCounts X Y) (hu : u ≠ 0) :
    (∃ t, X = move (dilate u X) t) ↔ ∃ t, Y = move (dilate u Y) t := by
  rw [← cost_affine hu,← cost_affine hu,h.cost_eq hu]

/-- Scalar stabilizers coincide without assuming aligned pair counts. -/
theorem SixCounts.stabilizer (h : SixCounts X Y) (hu : u ≠ 0)
    (cx : ∑ x ∈ X, x = 0) (cy : ∑ y ∈ Y, y = 0) :
    dilate u X = X ↔ dilate u Y = Y := by
  rw [← cost_centered hu cx,← cost_centered hu cy,h.cost_eq hu]

theorem by_single_symmetry {R : Type*} [CommRing R] [IsDomain R] (ρ : R →+* ZMod p)
    (tie : SixCounts X Y) (pairs : PairCounts X Y) (center : Centered X Y)
    (nu : u ≠ 0) (ns : u^2 ≠ 1) (sx : dilate u X = X)
    (proof : ∀ n, Even n → 6 ≤ n → n ≤ 2*X.card → u^n = 1 →
      ∃ i, B X i ≠ 0 ∧ Active X ρ (n+i)) : X = Y ∨ X = refl Y :=
  by_symmetry ρ tie pairs center nu ns sx ((tie.stabilizer nu center.cx center.cy).mp sx) proof

/-- Reflection is exceptional. After aligning pairs there is no frequency
condition to check, even when the marked set is only known to be symmetric on one side. -/
theorem by_reflection (tie : SixCounts X Y) (a : Aligned X Y) (sx : refl X = X) : X = Y := by
  have re (Z : Finset (ZMod p)) : dilate (-1) Z = refl Z := by simp [dilate,refl]
  have both := tie.stabilizer (neg_ne_zero.mpr one_ne_zero) a.cx a.cy
  rw [re,re] at both
  have zero (Z : Finset (ZMod p)) (fixed : refl Z = Z) (i : ℕ) : C Z i = 0 := by
    have h := congrFun (C_refl Z) i
    rw [fixed,Pi.neg_apply] at h
    apply (mul_eq_zero.mp _).resolve_left a.two
    rw [two_mul];exact eq_neg_iff_add_eq_zero.mp h
  exact eq_of_C a.two a.size (by have := a.bound;omega) a.nz a.pairs
    (fun i _ => (zero X sx i).trans (zero Y (both.mp sx) i).symm)

/-- Only sums of two individually fixed odd weights need to be tested. -/
theorem by_fixed_odd_weights {R : Type*} [CommRing R] [IsDomain R] (ρ : R →+* ZMod p)
    (tie : SixCounts X Y) (pairs : PairCounts X Y) (center : Centered X Y)
    (nu : u ≠ 0) (nu1 : u ≠ 1) (sx : dilate u X = X)
    (proof : ∀ r j, Odd r → Odd j → 3 ≤ r → r ≤ j → j ≤ X.card →
      u^r = 1 → u^j = 1 → ∃ i, B X i ≠ 0 ∧ Active X ρ (r+j+i)) :
    X = Y ∨ X = refl Y := by
  have a := pairs.aligned center
  have sy := (tie.stabilizer nu a.cx a.cy).mp sx
  by_contra! bad
  obtain ⟨Z,hz,r,j,g⟩ := a.gap bad.1 bad.2
  have scal (l : ℕ) : C Z l = u^(l+1)*C Z l := by
    rcases hz with h|h
    · rw [h]; exact (scale nu sy l).2.1
    · rw [h,C_refl,Pi.neg_apply,mul_neg]
      exact congrArg Neg.neg (scale nu sy l).2.1
  have fixedR : u^(r+1) = 1 := by
    apply mul_right_cancel₀ g.plusC.2
    rw [Pi.add_apply,mul_add,← (scale nu sx r).2.1,← scal,one_mul]
  have fixedJ : u^(j+1) = 1 := by
    apply mul_right_cancel₀ g.minusC.2
    rw [Pi.sub_apply,mul_sub,← (scale nu sx j).2.1,← scal,one_mul]
  have ns : u^2 ≠ 1 := by
    intro bad
    obtain ⟨t,ht⟩ := g.evenU
    rw [pow_succ,ht,← two_mul,pow_mul,bad,one_pow,one_mul] at fixedR
    exact nu1 fixedR
  have odd (n : ℕ) (ev : Even n) : Odd (n+1) := by
    obtain ⟨t,ht⟩ := ev
    exact ⟨t,by omega⟩
  have := g.low
  have := g.order
  have := g.high
  obtain ⟨i,bi,vi⟩ := proof _ _ (odd _ g.evenU) (odd _ g.evenV)
    (by omega) (by omega) (by omega) fixedR fixedJ
  rw [show r+1+(j+1) = r+j+2 by omega] at vi
  have e := shift_sym (j := r+j) a nu ns sx sy bi (transfer ρ tie.data pairs.detectors vi)
  apply g.firstD.2
  rw [Pi.sub_apply]
  rcases hz with h|h
  · rw [h,e,sub_self]
  · rw [h,D_refl,e,sub_self]

assert_kernel_only by_reflection
assert_kernel_only by_fixed_odd_weights
#print axioms by_fixed_odd_weights

assert_kernel_only SixCounts.affine_stabilizer
assert_kernel_only SixCounts.stabilizer
assert_kernel_only by_single_symmetry
#print axioms SixCounts.affine_stabilizer
#print axioms SixCounts.stabilizer
#print axioms by_single_symmetry

assert_kernel_only eq_of_reg
assert_kernel_only translate_of_reg
assert_kernel_only SixCounts.cost_eq
assert_kernel_only cost_zero

end
end TetraStereo.Four.Midpoint
