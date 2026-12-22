import TetraStereo.Combinatorics.FourLawCycLists
import TetraStereo.Combinatorics.FourLawFreeDeck

/-! The centered multiplicative triple counts are precisely h times the
ordinary cyclic three-deck of the occupied cosets. -/

namespace TetraStereo.Four.Law.Spectral.Binary.Cyclic
open Finset Midpoint
noncomputable section
set_option maxHeartbeats 1600000

variable {p n : ℕ} [Fact p.Prime]
  {g u : ZMod p} {X Y : Finset (ZMod p)}

/-- Occupancy of the multiplicative cosets, excluding the center. -/
def cosets (X : Finset (ZMod p)) (g : ZMod p) (j : ZMod n) : ℂ :=
  if g^j.val ∈ X then 1 else 0

theorem binary_cosets (X : Finset (ZMod p)) (g : ZMod p) (j : ZMod n) :
    cosets X g j = 0 ∨ cosets X g j = 1 := by
  unfold cosets
  split <;> simp

private theorem fixed (hg : IsPrimitiveRoot g (p-1)) (size : p-1 = orderOf u*n)
    (sym : dilate u X = X) : dilate (g^n) X = X := by
  have nz := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  haveI : NeZero (orderOf u) := ⟨fun h => by rw [h,zero_mul] at size; omega⟩
  have hu : IsPrimitiveRoot u (orderOf u) := IsPrimitiveRoot.iff_orderOf.mpr rfl
  obtain ⟨k,_,hk⟩ := hu.eq_pow_of_pow_eq_one (show (g^n)^(orderOf u) = 1 by
    rw [← pow_mul,mul_comm,← size,hg.pow_eq_one])
  rw [← hk]
  exact Free.fixed_pow sym k

theorem cosets_cast (hg : IsPrimitiveRoot g (p-1)) (size : p-1 = orderOf u*n)
    (sym : dilate u X = X) (j : ℕ) :
    cosets X g (j : ZMod n) = if g^j ∈ X then 1 else 0 := by
  have ne := hg.ne_zero (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'
  have eq : g^j ∈ X ↔ g^(j%n) ∈ X := by
    conv_lhs => rw [← Free.fixed_pow (fixed hg size sym) (j/n)]
    rw [dilate,mem_image]
    have e : (g^n)^(j/n)*g^(j%n) = g^j := by
      rw [← pow_mul,← pow_add,add_comm,Nat.mod_add_div]
    constructor
    · rintro ⟨a,ha,ha'⟩
      have t := mul_left_cancel₀ (pow_ne_zero (j/n) (pow_ne_zero n ne)) (ha'.trans e.symm)
      rwa [← t]
    exact fun h => ⟨_,h,e⟩
  simp only [cosets,ZMod.val_natCast,eq]

variable [NeZero n]

private theorem blocks (f : ZMod n → ℂ) (h : ℕ) :
    ∑ j ∈ range (h*n), f j = h * ∑ j, f j := by
  have e : ∑ j, f j = ∑ i ∈ range n, f i := by
    refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
      (fun _ _ _ _ eq => ZMod.val_injective n eq) ?_ (fun i _ => by simp)
    exact fun j hj => ⟨j,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hj)⟩
  rw [e]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    simp

theorem multiplicity (hg : IsPrimitiveRoot g (p-1)) (size : p-1 = orderOf u*n)
    (sym : dilate u X = X) (a b : ZMod n) :
    (Free.count X 1 (g^a.val) (g^b.val) : ℂ) =
      orderOf u * threeDeck (cosets X g) a b := by
  have hn := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  haveI : NeZero (p-1) := ⟨hn.ne'⟩
  let gen (j : ℕ) := Units.mk0 (g^j) (pow_ne_zero _ (hg.ne_zero hn.ne'))
  rw [Free.count,← sum_boole,threeDeck,← blocks,← size]
  symm
  apply sum_bij (fun j _ => gen j)
  · exact fun _ _ => mem_univ _
  · intro j hj k hk eq
    exact hg.pow_inj (mem_range.mp hj) (mem_range.mp hk) (congrArg Units.val eq)
  · intro d _
    obtain ⟨j,hj,e⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one d.ne_zero)
    exact ⟨j,mem_range.mpr hj,Units.ext e⟩
  intro j _
  have add (a : ZMod n) : cosets X g ((j : ZMod n)+a) = if g^j*g^a.val ∈ X then 1 else 0 := by
    rw [show (j : ZMod n)+a = ((j+a.val : ℕ) : ZMod n) by simp,
      cosets_cast hg size sym,pow_add]
  rw [cosets_cast hg size sym,add,add]
  simp only [gen,Units.val_mk0,mul_one]
  split_ifs <;> simp_all

theorem coset_deck (tie : SixCounts X Y) (cen : Centered X Y)
    (hg : IsPrimitiveRoot g (p-1)) (size : p-1 = orderOf u*n)
    (nu : u ≠ 0) (sym : dilate u X = X) (h : 2 ≤ orderOf u) (bound : p-1 ≤ (orderOf u)^4) :
    dilate u Y = Y ∧ (0 ∈ X ↔ 0 ∈ Y) ∧
      threeDeck (n := n) (cosets X g) = threeDeck (cosets Y g) := by
  obtain ⟨sy,zero,counts⟩ := Free.deck tie cen u nu sym h bound
  refine ⟨sy,zero,?_⟩
  funext a b
  apply mul_left_cancel₀ (by exact_mod_cast (show orderOf u ≠ 0 by omega) : (orderOf u : ℂ) ≠ 0)
  rw [← multiplicity hg size sym,← multiplicity hg size sy]
  exact congrArg (Nat.cast (R := ℂ)) (counts _ _ _)

assert_kernel_only multiplicity
assert_kernel_only coset_deck
#print axioms coset_deck

end
end TetraStereo.Four.Law.Spectral.Binary.Cyclic
