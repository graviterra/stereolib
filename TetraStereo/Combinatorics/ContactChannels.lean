import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Module.Prod
import TetraStereo.Combinatorics.ContactDefect

/-! # Signed half-sums with distinguished half-sum channels

All differences are observed. Only the half-sums on a set Q enter
the real subspace. A sign-product condition is needed on Q and at
any other coordinate active in all four words. The second condition
disappears when the quartet includes a zero reading.
-/

namespace TetraStereo.Combinatorics.ContactChannels

open ContactDefect
open scoped Classical

abbrev Slot := Bool × Bool
abbrev Row (I : Type*) := I → Slot

def sign (b : Bool) : ℤ := if b then -1 else 1
def D (p : Slot) := (sign p.1 - sign p.2) / 2
def U (p : Slot) := (sign p.1 + sign p.2) / 2
def bit (p : Slot) : ZMod 2 := if p.1 ^^ p.2 then 1 else 0
def flip (b : Bool) (p : Slot) : Slot := (p.1 ^^ b,p.2 ^^ b)

def product (p q r s : Slot) : ℤ := sign p.1 * sign q.1 * sign r.1 * sign s.1

def active (p q r s : Slot) := bit p ≠ 0 ∧ bit q ≠ 0 ∧ bit r ≠ 0 ∧ bit s ≠ 0

instance (p q r s : Slot) : Decidable (active p q r s) := by unfold active; infer_instance

/-- Reconstruct the two signs using the required half-difference.
An unobserved half-sum can be chosen positive whenever it is free. -/
def output (seen : Bool) (p q r s : Slot) : Slot :=
  let d := (D p + D q + D r + D s) / 2
  let u := if seen then (U p + U q + U r + U s) / 2 else if d = 0 then 1 else 0
  (decide (u+d < 0),decide (u-d < 0))

theorem bit_eq : ∀ p : Slot, bit p = (D p : ZMod 2) := by decide

private theorem changes : ∀ (p : Slot) (b : Bool), bit (flip b p) = bit p ∧
    D (flip b p) = sign b * D p ∧ U (flip b p) = sign b * U p ∧
    sign (flip b p).1 = sign b * sign p.1 := by decide

/-- Exact local sign arithmetic for every one of the 256 quadruples. -/
theorem local_half : ∀ (p q r s : Slot) (seen : Bool),
    bit p + bit q + bit r + bit s = 0 →
    ((seen = true ∨ active p q r s) → product p q r s = -1) →
    2 * D (output seen p q r s) = D p + D q + D r + D s ∧
    (seen = true → 2 * U (output seen p q r s) = U p + U q + U r + U s) := by
  decide

variable {I : Type*}
abbrev Channels (Q : Set I) := (I → ℝ) × (Q → ℝ)

def readings (x : Row I) : Word I := fun i => bit (x i)
def observe (Q : Set I) (x : Row I) : Channels Q :=
  (fun i => D (x i),fun i => U (x i.val))

def orient (b : Bool) (x : Row I) : Row I := fun i => flip b (x i)

def Critical (Q : Set I) (x y z w : Row I) (i : I) :=
  i ∈ Q ∨ active (x i) (y i) (z i) (w i)

def Even (x y z w : Row I) := readings x + readings y + readings z + readings w = 0

def Uniform (Q : Set I) (x y z w : Row I) (c : ℤ) :=
  ∀ i, Critical Q x y z w i → product (x i) (y i) (z i) (w i) = c

noncomputable def halfRow (Q : Set I) (x y z w : Row I) : Row I :=
  fun i => output (decide (i ∈ Q)) (x i) (y i) (z i) (w i)

variable {Q : Set I} {V : Submodule ℝ (Channels Q)} {x y z w : Row I} {c : ℤ}

theorem orient_readings (a : Bool) (x : Row I) : readings (orient a x) = readings x :=
  funext fun i => (changes (x i) a).1

theorem orient_mem (a : Bool) (hx : observe Q x ∈ V) : observe Q (orient a x) ∈ V := by
  have e : observe Q (orient a x) = (sign a : ℝ) • observe Q x := by
    apply Prod.ext
    · funext i
      change (D (flip a (x i)) : ℝ) = (sign a : ℝ) * (D (x i) : ℝ)
      rw [(changes _ _).2.1,Int.cast_mul]
    · funext i
      change (U (flip a (x i.val)) : ℝ) = (sign a : ℝ) * (U (x i.val) : ℝ)
      rw [(changes _ _).2.2.1,Int.cast_mul]
  rw [e]
  exact V.smul_mem _ hx

private theorem local_eq (even : Even x y z w) (odd : Uniform Q x y z w (-1)) (i : I) :
    2 * D (halfRow Q x y z w i) = D (x i) + D (y i) + D (z i) + D (w i) ∧
    (i ∈ Q → 2 * U (halfRow Q x y z w i) = U (x i) + U (y i) + U (z i) + U (w i)) := by
  have h := local_half (x i) (y i) (z i) (w i) (decide (i ∈ Q)) (congrFun even i)
    (by simpa only [decide_eq_true_eq] using odd i)
  exact ⟨h.1,fun hi => h.2 (decide_eq_true hi)⟩

theorem half_eq (even : Even x y z w) (odd : Uniform Q x y z w (-1)) :
    observe Q (halfRow Q x y z w) =
      (2 : ℝ)⁻¹ • (observe Q x + observe Q y + observe Q z + observe Q w) := by
  apply Prod.ext
  · funext i
    simp only [observe,Prod.smul_fst,Prod.fst_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    rw [← Int.cast_add,← Int.cast_add,← Int.cast_add,← (local_eq even odd i).1,
      Int.cast_mul,Int.cast_ofNat]
    ring
  · funext i
    simp only [observe,Prod.smul_snd,Prod.snd_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    rw [← Int.cast_add,← Int.cast_add,← Int.cast_add,← (local_eq even odd i.val).2 i.property,
      Int.cast_mul,Int.cast_ofNat]
    ring

theorem half_mem (hx : observe Q x ∈ V) (hy : observe Q y ∈ V)
    (hz : observe Q z ∈ V) (hw : observe Q w ∈ V)
    (even : Even x y z w) (odd : Uniform Q x y z w (-1)) :
    observe Q (halfRow Q x y z w) ∈ V := by
  rw [half_eq even odd]
  exact V.smul_mem _ (V.add_mem (V.add_mem (V.add_mem hx hy) hz) hw)

theorem half_mask (even : Even x y z w) (odd : Uniform Q x y z w (-1)) (i : I) :
    readings (halfRow Q x y z w) i =
    (((D (x i) + D (y i) + D (z i) + D (w i))/2 : ℤ) : ZMod 2) := by
  rw [readings,bit_eq,← (local_eq even odd i).1]
  congr 1
  omega

private theorem orient_even (a b c d : Bool) (even : Even x y z w) :
    Even (orient a x) (orient b y) (orient c z) (orient d w) := by
  simpa only [Even,orient_readings] using even

private theorem orient_uniform (a b e d : Bool) (uniform : Uniform Q x y z w c) :
    Uniform Q (orient a x) (orient b y) (orient e z) (orient d w)
      (sign a * sign b * sign e * sign d * c) := by
  intro i hi
  have r (p : Slot) (j : Bool) := (changes p j).1
  have s (p : Slot) (j : Bool) := (changes p j).2.2.2
  have old : Critical Q x y z w i := by
    simpa only [Critical,active,orient,r] using hi
  rw [← uniform i old]
  simp only [product,orient,s]
  ring

/-- Any global orientations making the common product negative give
an admitted row, with the indicated half-sum on every coordinate. -/
theorem reorient (hx : observe Q x ∈ V) (hy : observe Q y ∈ V)
    (hz : observe Q z ∈ V) (hw : observe Q w ∈ V)
    (even : Even x y z w) (uniform : Uniform Q x y z w c) (a b e d : Bool)
    (odd : sign a * sign b * sign e * sign d * c = -1) :
    let row := halfRow Q (orient a x) (orient b y) (orient e z) (orient d w)
    observe Q row ∈ V ∧ ∀ i, readings row i =
      (((sign a * D (x i) + sign b * D (y i) + sign e * D (z i) +
        sign d * D (w i))/2 : ℤ) : ZMod 2) := by
  have r := orient_uniform a b e d uniform
  rw [odd] at r
  have p := orient_even a b e d even
  refine ⟨half_mem (orient_mem a hx) (orient_mem b hy) (orient_mem e hz) (orient_mem d hw)
    p r,fun i => ?_⟩
  have mul (q : Slot) (j : Bool) := (changes q j).2.1
  simpa only [orient,mul] using half_mask p r i

def Admitted (V : Submodule ℝ (Channels Q)) (m : Word I) :=
  ∃ row, observe Q row ∈ V ∧ readings row = m

private theorem mask_shift (x y z w : ℤ) (a b : Bool) :
    (((sign a * x + sign b * y + sign false * z + sign (a ^^ b) * w) / 2 : ℤ) : ZMod 2) =
    (((x+y+z+w) / 2 : ℤ) : ZMod 2) +
      ((if a then (x : ZMod 2) + w else 0) + (if b then (y : ZMod 2) + w else 0)) := by
  cases a <;> cases b <;>
    simp only [sign,Bool.false_eq_true,if_false,if_true,Bool.false_xor,Bool.true_xor,
      Bool.not_false,Bool.not_true,zero_add,add_zero,← Int.cast_add,ZMod.intCast_eq_intCast_iff'] <;>
    omega

/-- Flipping two rows at a time yields an affine rectangle, possibly
degenerate, with directions the first two readings relative to the fourth. -/
theorem corners (hx : observe Q x ∈ V) (hy : observe Q y ∈ V)
    (hz : observe Q z ∈ V) (hw : observe Q w ∈ V)
    (even : Even x y z w) (odd : Uniform Q x y z w (-1)) (d : Bool × Bool) :
    Admitted V (readings (halfRow Q x y z w) +
      corner (readings x + readings w) (readings y + readings w) d) := by
  have signs : sign d.1 * sign d.2 * sign false * sign (d.1 ^^ d.2) * -1 = -1 := by
    rcases d with ⟨_|_,_|_⟩ <;> decide
  obtain ⟨mem,eq⟩ := reorient hx hy hz hw even odd _ _ _ _ signs
  refine ⟨_,mem,?_⟩
  funext i
  rw [eq,Pi.add_apply,half_mask even odd,mask_shift]
  rcases d with ⟨_|_,_|_⟩ <;> simp only [corner,readings,bit_eq,Pi.add_apply,Pi.zero_apply,
    Bool.false_eq_true,if_false,if_true]

/-- An unspecified common sign suffices, with no nonemptiness
requirement on the distinguished coordinates. -/
theorem rectangle (hx : observe Q x ∈ V) (hy : observe Q y ∈ V)
    (hz : observe Q z ∈ V) (hw : observe Q w ∈ V)
    (even : Even x y z w) (uniform : Uniform Q x y z w c) (hc : c = 1 ∨ c = -1) :
    ∃ m, ∀ d, Admitted V (m + corner (readings x + readings w) (readings y + readings w) d) := by
  let a := decide (c = 1)
  have e : sign a * sign false * sign false * sign false * c = -1 := by
    rcases hc with rfl | rfl <;> decide
  have odd := orient_uniform a false false false uniform
  rw [e] at odd
  have rect := corners (orient_mem a hx) (orient_mem false hy) (orient_mem false hz)
    (orient_mem false hw) (orient_even _ _ _ _ even) odd
  simp only [orient_readings] at rect
  exact ⟨_,rect⟩

/-- The zero reading removes any sign restriction away from Q. -/
theorem zero_rectangle (hx : observe Q x ∈ V) (hy : observe Q y ∈ V)
    (hz : observe Q z ∈ V) (hw : observe Q w ∈ V)
    (zero : readings w = 0) (xor : readings x + readings y + readings z = 0)
    (uniform : ∀ i ∈ Q, product (x i) (y i) (z i) (w i) = c) (hc : c = 1 ∨ c = -1) :
    ∃ m, ∀ d, Admitted V (m + corner (readings x) (readings y) d) := by
  have even : Even x y z w := by rw [Even,zero,add_zero,xor]
  have all : Uniform Q x y z w c := by
    intro i hi
    rcases hi with seen | full
    · exact uniform i seen
    · exact (full.2.2.2 (congrFun zero i)).elim
  simpa only [zero,add_zero] using rectangle hx hy hz hw even all hc

assert_kernel_only TetraStereo.Combinatorics.ContactChannels.bit_eq
assert_kernel_only TetraStereo.Combinatorics.ContactChannels.local_half
assert_kernel_only TetraStereo.Combinatorics.ContactChannels.orient_readings
assert_kernel_only TetraStereo.Combinatorics.ContactChannels.orient_mem
assert_kernel_only TetraStereo.Combinatorics.ContactChannels.half_eq
assert_kernel_only TetraStereo.Combinatorics.ContactChannels.half_mem
assert_kernel_only TetraStereo.Combinatorics.ContactChannels.half_mask
assert_kernel_only TetraStereo.Combinatorics.ContactChannels.reorient
assert_kernel_only TetraStereo.Combinatorics.ContactChannels.corners
assert_kernel_only TetraStereo.Combinatorics.ContactChannels.rectangle
assert_kernel_only TetraStereo.Combinatorics.ContactChannels.zero_rectangle

end TetraStereo.Combinatorics.ContactChannels
