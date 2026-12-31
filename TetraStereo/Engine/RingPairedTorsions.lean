import TetraStereo.KernelOnly
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two exocyclic alkene torsions at a fixed reported (3E,5E) assignment

Source: Y. Kia, H. Osman, V. Murugaiyah, M. Hemamalini and H.-K. Fun,
Acta Crystallographica E67 (2011), o1299–o1300, geometric parameters and
structure description, https://journals.iucr.org/e/issues/2011/06/00/lh5234/
and https://doi.org/10.1107/S1600536811015984/lh5234sup1.cif .

The two independent molecules of (3E,5E)-3,5-dibenzylidene-1-[3-(piperidin-1-yl)
propanoyl]piperidin-4-one have the following torsions in degrees, in the
published atom order (A or B suffix on each atom).

| row | C1–C5=C14–C15 | C1–C2=C21–C22 |
| --- | --- | --- |
| A | −174.96(14) | −178.37(15) |
| B | +178.74(14) | +176.08(14) |

The numbers in parentheses give standard uncertainties in the final digits.
We stress-test the numbers using boxes of radius k times each uncertainty.
The boxes make no probability or independence claim. A threshold below
classifies departure from 180 degrees, not CIP priority or E/Z. The support
is that of these two reported rows only, not the set of possible conformers.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingPairedTorsions

/-- The last two parameters are the printed center and uncertainty in
hundredths of a degree. The measured angle x is always in degrees. -/
def Window (k x center uncertainty : ℝ) : Prop :=
  center - uncertainty * k ≤ 100 * x ∧ 100 * x ≤ center + uncertainty * k

def rowA (k x y : ℝ) : Prop := Window k x (-17496) 14 ∧ Window k y (-17837) 15
def rowB (k x y : ℝ) : Prop := Window k x 17874 14 ∧ Window k y 17608 14

noncomputable def departure (x : ℝ) : ℝ := 180 - |x|

/-- Use a strict upper test. Equality with the cutoff belongs to the low class. -/
def Separates (k t : ℝ) : Prop :=
  ∀ x y, (rowA k x y → t < departure x ∧ departure y ≤ t) ∧
    (rowB k x y → departure x ≤ t ∧ t < departure y)

variable {k t : ℝ}

/-- Both limiting bounds are attained at actual corners of the two boxes.
We restrict the radius to the range where all angles remain in [-180,180]. -/
theorem cutoffs (hk : 0 ≤ k) (h9 : k ≤ 9) :
    Separates k t ↔ 163 + 15 * k ≤ 100 * t ∧ 100 * t < 392 - 14 * k := by
  constructor
  · intro h
    have a : rowA k (-17496 / 100) ((-17837 + 15 * k) / 100) := by
      unfold rowA Window
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have b : rowB k (17874 / 100) ((17608 + 14 * k) / 100) := by
      unfold rowB Window
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have lo := ((h _ _).1 a).2
    have hi := ((h _ _).2 b).2
    unfold departure at lo hi
    rw [abs_of_nonpos (show (-17837 + 15 * k) / 100 ≤ 0 by linarith)] at lo
    rw [abs_of_nonneg (show 0 ≤ (17608 + 14 * k) / 100 by linarith)] at hi
    exact ⟨by linarith, by linarith⟩
  rintro ⟨ht, hu⟩ x y
  constructor
  · rintro ⟨⟨xl,xu⟩,⟨yl,yu⟩⟩
    unfold departure
    rw [abs_of_nonpos (show x ≤ 0 by linarith),
      abs_of_nonpos (show y ≤ 0 by linarith)]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨⟨xl,xu⟩,⟨yl,yu⟩⟩
    unfold departure
    rw [abs_of_nonneg (show 0 ≤ x by linarith),
      abs_of_nonneg (show 0 ≤ y by linarith)]
    exact ⟨by linarith, by linarith⟩

theorem sharp_radius (hk : 0 ≤ k) (h9 : k ≤ 9) :
    (∃ t, Separates k t) ↔ k < 229 / 29 := by
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨lo, hi⟩ := (cutoffs hk h9).mp h
    linarith
  intro h
  refine ⟨(163 + 15 * k) / 100, (cutoffs hk h9).mpr ?_⟩
  exact ⟨by linarith, by linarith⟩

theorem three_units :
    Separates 3 t ↔ 208 / 100 ≤ t ∧ t < 350 / 100 := by
  rw [cutoffs (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)]
  constructor <;> rintro ⟨lo, hi⟩ <;> exact ⟨by linarith, by linarith⟩

theorem stable (low : 21 / 10 ≤ t) (high : t ≤ 34 / 10) : Separates 3 t :=
  three_units.mpr ⟨by linarith, by linarith⟩

theorem off_plane {x y : ℝ} (h : rowA 3 x y ∨ rowB 3 x y) :
    0 < departure x ∧ 0 < departure y := by
  rcases h with ⟨⟨xl,xu⟩,⟨yl,yu⟩⟩ | ⟨⟨xl,xu⟩,⟨yl,yu⟩⟩
  · unfold departure
    rw [abs_of_nonpos (show x ≤ 0 by linarith),
      abs_of_nonpos (show y ≤ 0 by linarith)]
    exact ⟨by linarith, by linarith⟩
  · unfold departure
    rw [abs_of_nonneg (show 0 ≤ x by linarith),
      abs_of_nonneg (show 0 ≤ y by linarith)]
    exact ⟨by linarith, by linarith⟩

/-- An observation must have one common row. The row bit is true for A. -/
def Seen (k t : ℝ) (a u v : Bool) : Prop :=
  ∃ x y, (if a then rowA k x y else rowB k x y) ∧
    (u = true ↔ t < departure x) ∧ (v = true ↔ t < departure y)

theorem seen_iff (hk : 0 ≤ k) (h : Separates k t) (a u v : Bool) :
    Seen k t a u v ↔ u = a ∧ v = !a := by
  cases a
  · simp only [Seen, Bool.false_eq_true, if_false, Bool.not_false]
    constructor
    · rintro ⟨x,y,r,hx,hy⟩
      obtain ⟨l,g⟩ := (h x y).2 r
      exact ⟨by simpa [not_lt_of_ge l] using hx, hy.mpr g⟩
    rintro ⟨rfl,rfl⟩
    have b : rowB k (17874 / 100) (17608 / 100) := by
      unfold rowB Window
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    obtain ⟨l,g⟩ := (h _ _).2 b
    exact ⟨_, _, b, by simp [not_lt_of_ge l], by simp [g]⟩
  · simp only [Seen, if_true, Bool.not_true]
    constructor
    · rintro ⟨x,y,r,hx,hy⟩
      obtain ⟨g,l⟩ := (h x y).1 r
      exact ⟨hx.mpr g, by simpa [not_lt_of_ge l] using hy⟩
    rintro ⟨rfl,rfl⟩
    have a : rowA k (-17496 / 100) (-17837 / 100) := by
      unfold rowA Window
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    obtain ⟨g,l⟩ := (h _ _).1 a
    exact ⟨_, _, a, by simp [g], by simp [not_lt_of_ge l]⟩

def Joint (k t : ℝ) (u v : Bool) : Prop := ∃ a, Seen k t a u v

theorem joint_iff (hk : 0 ≤ k) (h : Separates k t) (u v : Bool) :
    Joint k t u v ↔ u ≠ v := by
  simp only [Joint, seen_iff hk h]
  cases u <;> cases v <;> simp

/-- Each marginal admits either reading. The two diagonal pairs are spurious. -/
theorem marginals (low : 21 / 10 ≤ t) (high : t ≤ 34 / 10) (u : Bool) :
    Joint 3 t u (!u) ∧ Joint 3 t (!u) u ∧ ¬ Joint 3 t u u := by
  simp only [joint_iff (by norm_num) (stable low high)]
  cases u <;> decide

/-- A paired reading distinguishes A and B. Erasing it preserves a single
answer at every admitted pair precisely for labels shared by the two rows.
The reported (3E,5E) is an example of a shared label supplied by the paper. -/
theorem common_label_iff {α : Type} (label : Bool → α) (d : α)
    (hk : 0 ≤ k) (h : Separates k t) :
    (∀ u v, Joint k t u v → ∀ z, (∃ a, Seen k t a u v ∧ label a = z) ↔ z = d) ↔
      label true = d ∧ label false = d := by
  constructor
  · intro e
    have f (a : Bool) : label a = d := by
      have s := (seen_iff hk h a a (!a)).mpr ⟨rfl, rfl⟩
      exact (e a (!a) ⟨a, s⟩ (label a)).mp ⟨a, s, rfl⟩
    exact ⟨f true, f false⟩
  rintro ⟨ht,hf⟩ u v ⟨a,ha⟩ z
  have f (b : Bool) : label b = d := by cases b <;> assumption
  exact ⟨fun ⟨b,_,hb⟩ => hb.symm.trans (f b), fun e => ⟨a,ha,(f a).trans e.symm⟩⟩

/-- The larger departure survives either ordering of the two arms. -/
def SeparatesMax (k t : ℝ) : Prop :=
  ∀ x y, (rowA k x y → t < max (departure x) (departure y)) ∧
    (rowB k x y → max (departure x) (departure y) ≤ t)

theorem max_cutoffs (hk : 0 ≤ k) (h9 : k ≤ 9) :
    SeparatesMax k t ↔ 392 + 14 * k ≤ 100 * t ∧ 100 * t < 504 - 14 * k := by
  constructor
  · intro h
    have a : rowA k ((-17496 - 14 * k) / 100) (-17837 / 100) := by
      unfold rowA Window
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have b : rowB k (17874 / 100) ((17608 - 14 * k) / 100) := by
      unfold rowB Window
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have lo := (max_le_iff.mp ((h _ _).2 b)).2
    have hi := lt_max_iff.mp ((h _ _).1 a)
    unfold departure at lo hi
    rw [abs_of_nonneg (show 0 ≤ (17608 - 14 * k) / 100 by linarith)] at lo
    rw [abs_of_nonpos (show (-17496 - 14 * k) / 100 ≤ 0 by linarith),
      abs_of_nonpos (show (-17837 / 100 : ℝ) ≤ 0 by norm_num)] at hi
    exact ⟨by linarith, by rcases hi with p | p <;> linarith⟩
  rintro ⟨ht,hu⟩ x y
  constructor
  · rintro ⟨⟨xl,xu⟩,_⟩
    apply lt_max_iff.mpr
    left
    unfold departure
    rw [abs_of_nonpos (show x ≤ 0 by linarith)]
    linarith
  · rintro ⟨⟨xl,xu⟩,⟨yl,yu⟩⟩
    unfold departure
    rw [max_le_iff, abs_of_nonneg (show 0 ≤ x by linarith),
      abs_of_nonneg (show 0 ≤ y by linarith)]
    exact ⟨by linarith, by linarith⟩

/-- At four standard uncertainties the two intervals for the maximum touch. -/
theorem max_sharp_radius (hk : 0 ≤ k) (h9 : k ≤ 9) :
    (∃ t, SeparatesMax k t) ↔ k < 4 := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨lo,hi⟩ := (max_cutoffs hk h9).mp h
    linarith
  intro h
  refine ⟨(392 + 14 * k) / 100, (max_cutoffs hk h9).mpr ?_⟩
  exact ⟨by linarith, by linarith⟩

/-- At three standard uncertainties the unordered maximum identifies the
row for any threshold in [4.34, 4.62) degrees, for example 4.5 degrees. -/
theorem unordered_three (low : 434 / 100 ≤ t) (high : t < 462 / 100)
    (a : Bool) {x y : ℝ} (r : if a then rowA 3 x y else rowB 3 x y) :
    (t < max (departure x) (departure y) ↔ a = true) ∧
    (t < max (departure y) (departure x) ↔ a = true) := by
  have h : SeparatesMax 3 t :=
    (max_cutoffs (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)).mpr ⟨by linarith, by linarith⟩
  rw [max_comm (departure y) (departure x), and_self]
  cases a
  · change rowB 3 x y at r
    simp [not_lt_of_ge ((h x y).2 r)]
  · change rowA 3 x y at r
    simp [(h x y).1 r]

assert_kernel_only cutoffs
assert_kernel_only sharp_radius
assert_kernel_only three_units
assert_kernel_only stable
assert_kernel_only off_plane
assert_kernel_only seen_iff
assert_kernel_only joint_iff
assert_kernel_only marginals
assert_kernel_only common_label_iff
assert_kernel_only max_cutoffs
assert_kernel_only max_sharp_radius
assert_kernel_only unordered_three

end TetraStereo.Engine.RingPairedTorsions
