import TetraStereo.Combinatorics.UniversalRingFlexSquareLift
import Mathlib.Data.Finset.Max

/-!
# Factor-pair sampling and the exact optimum for every square

There is no prime restriction. For n=mq use m rotations, one carefully
chosen lift per residue mod m, and all q reflections whose exponent is
a multiple of m. A single cross comparison detects each reflection.
Two within-row comparisons together detect each rotation, even if that
rotation is not an actual difference. Both the selector and the tests
operate without knowing the hidden subgroup.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Flex.Square
open DihedralGroup Finset

variable {n m q : ℕ} [NeZero n] [NeZero m]

section Choose
variable (f : ZMod n →+* ZMod m) (onto : Function.Surjective f)

/-- A finite search for a simultaneous lift. -/
def options (i : ZMod m) : Finset ℕ :=
  (range n).filter fun a =>
    f a = i ∧ ∀ y : ZMod n, f y = i → ∃ z : ZMod n, (a : ZMod n) = y * z

omit [NeZero m] in
include onto in
theorem found (i : ZMod m) : (options f i).Nonempty := by
  obtain ⟨x,hx,best⟩ := common_lift f onto i
  exact ⟨x.val,mem_filter.mpr ⟨mem_range.mpr x.val_lt,by
    rw [ZMod.natCast_zmod_val]
    exact ⟨hx,best⟩⟩⟩

def pick (i : ZMod m) : ZMod n := ((options f i).min' (found f onto i) : ℕ)

omit [NeZero m] in
theorem pick_spec :
    Function.RightInverse (pick f onto) f ∧ ∀ x, x ∣ pick f onto (f x) := by
  have good (i : ZMod m) : f (pick f onto i) = i ∧
      ∀ y : ZMod n, f y = i → y ∣ pick f onto i := by
    have mem := min'_mem (options f i) (found f onto i)
    unfold options at mem
    exact (mem_filter.mp mem).2
  exact ⟨fun i => (good i).1,fun x => (good (f x)).2 x rfl⟩

end Choose

def rows (q : ℕ) (t : ZMod m → ZMod n) : Finset (DihedralGroup n) :=
  (univ.image fun i => r (-(t i))) ∪ ((range q).image fun j => sr ((m*j : ℕ) : ZMod n))

omit [NeZero n] in
theorem rows_card (t : ZMod m → ZMod n) : (rows q t).card ≤ m + q := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact card_image_le.trans ((card_univ.trans (ZMod.card m)).le)
  exact card_image_le.trans (card_range _).le

omit [NeZero n] in
theorem first_row (q : ℕ) (t : ZMod m → ZMod n) (i : ZMod m) :
    r (-(t i)) ∈ rows q t :=
  mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

theorem second_row (size : n = m*q) (t : ZMod m → ZMod n)
    (f : ZMod n →+* ZMod m) {x : ZMod n} (h : f x = 0) : sr x ∈ rows q t := by
  have mod : (x.val : ZMod m) = 0 := by
    rw [← map_natCast f x.val,ZMod.natCast_zmod_val,h]
  obtain ⟨j,e⟩ := (ZMod.natCast_eq_zero_iff _ _).mp mod
  have low : m*j < m*q := e.ge.trans_lt (x.val_lt.trans_eq size)
  exact mem_union.mpr (Or.inr (mem_image.mpr
    ⟨j,mem_range.mpr (Nat.lt_of_mul_lt_mul_left low),by rw [← e,ZMod.natCast_zmod_val]⟩))

theorem rotation_multiple {x y : ZMod n} (dvd : x ∣ y)
    {H : Subgroup (DihedralGroup n)} (h : r x ∈ H) : r y ∈ H := by
  obtain ⟨k,rfl⟩ := dvd
  simpa only [r_pow,ZMod.natCast_zmod_val] using H.pow_mem h k.val

/-- No subgroup or prior knowledge of which differences are positive
enters this Boolean decoder. -/
def answer (f : ZMod n →+* ZMod m) (t : ZMod m → ZMod n)
    (same : DihedralGroup n → DihedralGroup n → Bool) : DihedralGroup n → Bool
  | r x => same (r 0) (r (-t (f x))) && same (sr 0) (sr (x - t (f x)))
  | sr x => same (sr (x - t (f x))) (r (-t (f x)))

theorem correct (size : n = m*q) (f : ZMod n →+* ZMod m) (t : ZMod m → ZMod n)
    (sect : Function.RightInverse t f) (div : ∀ x, x ∣ t (f x))
    (H : Subgroup (DihedralGroup n)) (same : DihedralGroup n → DihedralGroup n → Bool)
    (data : ∀ a ∈ rows q t, ∀ b ∈ rows q t, same a b = true ↔ a * b⁻¹ ∈ H)
    (g : DihedralGroup n) : answer f t same g = true ↔ g ∈ H := by
  have rot (x : ZMod n) := first_row q t (f x)
  have ref (x : ZMod n) := second_row size t f (split f sect div x).1
  have z : r 0 ∈ rows q t := by
    simpa only [zero_dvd_iff.mp (div 0),neg_zero] using rot 0
  cases g with
  | sr x =>
    rw [answer,data _ (ref x) _ (rot x),inv_r,neg_neg,sr_mul_r,sub_add_cancel]
  | r x =>
    rw [answer,Bool.and_eq_true,data _ z _ (rot x),data _ (second_row size t f (map_zero f)) _
      (ref x),inv_r,neg_neg,r_mul_r,zero_add,inv_sr,sr_mul_sr,sub_zero]
    constructor
    · rintro ⟨a,b⟩
      simpa only [r_mul_r,sub_add_cancel] using H.mul_mem b a
    intro h
    exact ⟨rotation_multiple (div x) h,rotation_multiple (split f sect div x).2.2 h⟩

theorem row_separates (size : n = m*q) (f : ZMod n →+* ZMod m) (t : ZMod m → ZMod n)
    (sect : Function.RightInverse t f) (div : ∀ x, x ∣ t (f x)) :
    Separates (rows q t) := by
  classical
  intro H K eq
  let same (a b : DihedralGroup n) := decide (a * b⁻¹ ∈ H)
  have d : ∀ a ∈ rows q t, ∀ b ∈ rows q t, same a b = true ↔ a * b⁻¹ ∈ H :=
    fun _ _ _ _ => decide_eq_true_iff
  apply Subgroup.ext
  intro g
  exact (correct size f t sect div H same d g).symm.trans
    (correct size f t sect div K same (fun a ha b hb => (d a ha b hb).trans (eq a ha b hb)) g)

/-- For every factorization n=mq a sample of size at most m+q suffices. -/
def schedule (size : n = m*q) : Finset (DihedralGroup n) :=
  let dvd : m ∣ n := ⟨q,size⟩
  rows q (pick (ZMod.castHom dvd (ZMod m)) (ZMod.castHom_surjective dvd))

theorem factor_pair (size : n = m*q) :
    Separates (schedule size) ∧ (schedule size).card ≤ m + q := by
  let dvd : m ∣ n := ⟨q,size⟩
  have spec := pick_spec (ZMod.castHom dvd (ZMod m)) (ZMod.castHom_surjective dvd)
  exact ⟨row_separates size _ _ spec.1 spec.2,rows_card _⟩

/-- Exactly twice the square root of the degree, for every square. -/
theorem all_squares (size : n = m^2) :
    let B := schedule (size.trans (pow_two m))
    Separates B ∧ B.card = 2*m ∧
      ∀ T : Finset (DihedralGroup n), Separates T → 2*m ≤ T.card := by
  intro B
  obtain ⟨sep,le⟩ := factor_pair (size.trans (pow_two m))
  have bound (T : Finset (DihedralGroup n)) (h : Separates T) : 2*m ≤ T.card := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [mul_pow,← size]
    exact lower h
  exact ⟨sep,le_antisymm (le.trans (two_mul m).ge) (bound B sep),bound⟩

assert_kernel_only found
assert_kernel_only pick_spec
assert_kernel_only rows_card
assert_kernel_only first_row
assert_kernel_only second_row
assert_kernel_only rotation_multiple
assert_kernel_only correct
assert_kernel_only row_separates
assert_kernel_only factor_pair
assert_kernel_only all_squares

end TetraStereo.Combinatorics.RingBoundary.Flex.Square
