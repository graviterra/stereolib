import TetraStereo.Engine.RingContactReading
import TetraStereo.Engine.RingStrychnine
import TetraStereo.Engine.RingMethylChair

/-!
# A uniform separation advantage can reverse at one sample

All moments are computed from the previously screened coordinate tables.
The individual readings used here are predictions at specified inputs.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactReplay
open RingContactReading RingContactRange RingContactOrder RingGeometryScreen RingProtonSignal
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem split_gap {L S : Test} (l : 0 < L.gap) (s : S.gap ≤ 0) : Better L S :=
  (better_iff L S).mpr ⟨Or.inl s,fun h => not_lt.mpr s ((h.resolve_left (not_le.mpr l)).1)⟩

theorem pure_fit {X : Type*} (J : X → Bool) (F : X → ℝ) (x : X)
    {e : ℝ} (he : 0 ≤ e) : fits J F (bit J x) (F x-e) (F x+e) := by
  refine ⟨F x,⟨1,fun _ => x,fun _ => 1,fun _ => zero_le_one,?_,?_,?_⟩,
    sub_le_self _ he,le_add_of_nonneg_right he⟩ <;> simp

/-- A pure boundary population shared by both intervals makes a single
interior discrepancy sufficient for strict inclusion. -/
theorem at_boundary {X : Type*} {J : X → Bool} {L S : X → ℝ} {r s : Profile}
    (hl : Exact J L r) (hs : Exact J S s) {x : X} {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (yes : fits J L p (L x-u) (L x+u)) (no : ¬ fits J S p (S x-v) (S x+v)) :
    Tighter J S L (S x-v) (S x+v) (L x-u) (L x+u) := by
  have up := ((exact_iff hl).mp yes.choose_spec.1).1
  have l := pure_fit J L x hu
  have h := pure_fit J S x hv
  refine ⟨⟨_,h⟩,?_,p,yes,no⟩
  intro q hq
  have uq := ((exact_iff hs).mp hq.choose_spec.1).1
  rw [fits_iff hl] at yes l ⊢
  rw [fits_iff hs] at no hq h
  unfold unit at uq
  unfold bit at l h
  split at l <;> rename_i hx
  · rw [if_pos hx] at h
    exact ⟨yes.1.trans (le_of_not_gt fun bad => no ⟨hq.1.trans bad.le,up.2.trans h.2⟩),uq.2.trans l.2⟩
  · rw [if_neg hx] at h
    exact ⟨l.1.trans uq.1,le_trans (le_of_not_gt fun bad =>
      no ⟨h.1.trans up.1,bad.le.trans hq.2⟩) yes.2⟩

namespace Alkaloid
open RingStrychnine
inductive Row where | a | b | c | d | e
def geom : Row → Geometry
  | .a => k1
  | .b => k3
  | .c => major
  | .d => k2
  | .e => minor
def alt (x : Row) := decide (0 < twist (geom x))
def L (x : Row) : ℝ := ↑(diagnostic (geom x))
def S (x : Row) : ℝ := ↑(geminal (geom x))

theorem length_order (x : Row) : d2 (geom x) 29 30 < d2 (geom x) 29 32 := by
  cases x <;> decide +kernel

def r : Profile := ⟨L .a,L .c,L .d,L .e,
  by unfold L; norm_cast; decide +kernel,by unfold L; norm_cast; decide +kernel⟩

theorem extremaL : Exact alt L r := by
  refine ⟨?_,?_,.a,.d,.c,.e,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl⟩
  · intro x
    change alt x = false → L .a ≤ L x ∧ L x ≤ L .c
    unfold L
    norm_cast
    cases x <;> decide +kernel
  · intro x
    change alt x = true → L .d ≤ L x ∧ L x ≤ L .e
    unfold L
    norm_cast
    cases x <;> decide +kernel

def s : Profile := ⟨S .b,S .a,S .e,S .d,
  by unfold S; norm_cast; decide +kernel,by unfold S; norm_cast; decide +kernel⟩

theorem extremaS : Exact alt S s := by
  refine ⟨?_,?_,.b,.e,.a,.d,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl⟩
  · intro x
    change alt x = false → S .b ≤ S x ∧ S x ≤ S .a
    unfold S
    norm_cast
    cases x <;> decide +kernel
  · intro x
    change alt x = true → S .e ≤ S x ∧ S x ≤ S .d
    unfold S
    norm_cast
    cases x <;> decide +kernel

theorem stronger {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (small : u ≤ L .d / 200) :
    Better ⟨r,u,hu⟩ ⟨s,v,hv⟩ := by
  apply split_gap
  · have gap : 2 * (L .d / 200) < L .d - L .c := by
      unfold L
      norm_cast
      decide +kernel
    change 0 < max (L .d - L .c) (L .a - L .e) - 2*u
    exact sub_pos.mpr (lt_of_lt_of_le (by linarith only [gap,small]) (le_max_left _ _))
  · have h : S .e ≤ S .a ∧ S .b ≤ S .d := by
      unfold S
      norm_cast
      decide +kernel
    change max (S .e - S .a) (S .b - S .d) - 2*v ≤ 0
    exact sub_nonpos.mpr (max_le (by linarith only [h,hv]) (by linarith only [h,hv]))

theorem long_compatible : possible alt L (19/25) (L .d) := by
  apply (exact_iff extremaL).mpr
  refine ⟨by unfold unit; norm_num,?_⟩
  change (1-19/25)*L .a + 19/25*L .d ≤ L .d ∧ L .d ≤ (1-19/25)*L .c + 19/25*L .e
  rw [show (19/25 : ℝ) = ↑(19/25 : ℚ) by norm_num]
  unfold L
  norm_cast
  decide +kernel

theorem short_unique {p : ℝ} (h : possible alt S p (S .d)) : p = 1 := by
  have gap : S .a < S .d := by unfold S; norm_cast; decide +kernel
  obtain ⟨hp,_,h'⟩ := (exact_iff extremaS).mp h
  change S .d ≤ (1-p)*S .a+p*S .d at h'
  exact le_antisymm hp.2 (by
    by_contra! a
    linarith only [h',mul_pos (sub_pos.mpr a) (sub_pos.mpr gap)])

theorem reversal :
    (0 < L .d / 200 ∧ 0 < S .d / 200) ∧
    fits alt L (19/25) (L .d - L .d/200) (L .d + L .d/200) ∧
    ¬ fits alt S (19/25) (S .d - S .d/200) (S .d + S .d/200) := by
  have pos : 0 < L .d/200 ∧ 0 < S .d/200 := by
    unfold L S
    norm_cast
    decide +kernel
  refine ⟨pos,⟨L .d,long_compatible,sub_le_self _ pos.1.le,le_add_of_nonneg_right pos.1.le⟩,?_⟩
  rintro ⟨m,hm,h,_⟩
  have hi := (exact_iff extremaS).mp hm |>.2.2
  have bad : (1-19/25)*S .a + 19/25*S .d < S .d - S .d/200 := by
    rw [show (19/25 : ℝ) = ↑(19/25 : ℚ) by norm_num]
    unfold S
    norm_cast
    decide +kernel
  exact not_lt.mpr (h.trans hi) bad

/-- Strict opposite answers before and after measuring, with one fixed
absolute tolerance per channel, each chosen at 0.5% of its K2 moment. -/
theorem opposite :
    Better ⟨r,L .d/200,reversal.1.1.le⟩ ⟨s,S .d/200,reversal.1.2.le⟩ ∧
    Tighter alt S L (S .d-S .d/200) (S .d+S .d/200) (L .d-L .d/200) (L .d+L .d/200) :=
  ⟨stronger reversal.1.1.le reversal.1.2.le le_rfl,at_boundary extremaL extremaS (x := .d)
    reversal.1.1.le reversal.1.2.le reversal.2.1 reversal.2.2⟩

assert_kernel_only opposite
assert_kernel_only length_order
assert_kernel_only extremaL
assert_kernel_only extremaS
assert_kernel_only stronger
assert_kernel_only long_compatible
assert_kernel_only short_unique
assert_kernel_only reversal
end Alkaloid

namespace Chair
open RingMethylChair
inductive Row where | a | b | c
def geom : Row → Geometry
  | .a => tilted
  | .b => axial
  | .c => equatorial
def alt (x : Row) := chair (geom x) false
def L (x : Row) : ℝ := ↑(long (geom x))
def S (x : Row) : ℝ := ↑(short (geom x))

def r : Profile := ⟨L .a,L .b,L .c,L .c,
  by unfold L; norm_cast; decide +kernel,le_rfl⟩

theorem extremaL : Exact alt L r := by
  refine ⟨?_,?_,.a,.c,.b,.c,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl⟩
  · intro x
    change alt x = false → L .a ≤ L x ∧ L x ≤ L .b
    unfold L
    norm_cast
    cases x <;> decide +kernel
  · intro x
    change alt x = true → L .c ≤ L x ∧ L x ≤ L .c
    unfold L
    norm_cast
    cases x <;> decide +kernel

def s : Profile := ⟨S .a,S .b,S .c,S .c,
  by unfold S; norm_cast; decide +kernel,le_rfl⟩

theorem extremaS : Exact alt S s := by
  refine ⟨?_,?_,.a,.c,.b,.c,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl⟩
  · intro x
    change alt x = false → S .a ≤ S x ∧ S x ≤ S .b
    unfold S
    norm_cast
    cases x <;> decide +kernel
  · intro x
    change alt x = true → S .c ≤ S x ∧ S x ≤ S .c
    unfold S
    norm_cast
    cases x <;> decide +kernel

theorem stronger :
    Better ⟨r,0,le_rfl⟩ ⟨s,0,le_rfl⟩ := by
  apply split_gap
  · have h : L .c < L .a := by unfold L; norm_cast; decide +kernel
    change 0 < max (L .c - L .b) (L .a - L .c) - 2*0
    rw [mul_zero,sub_zero]
    exact lt_of_lt_of_le (sub_pos.mpr h) (le_max_right _ _)
  · have h : S .a ≤ S .c ∧ S .c ≤ S .b := by
      unfold S
      norm_cast
      decide +kernel
    change max (S .c - S .b) (S .a - S .c) - 2*0 ≤ 0
    rw [mul_zero,sub_zero]
    exact max_le (sub_nonpos.mpr h.2) (sub_nonpos.mpr h.1)

theorem long_compatible : possible alt L (1/50) (L .a) := by
  apply (exact_iff extremaL).mpr
  refine ⟨by unfold unit; norm_num,?_⟩
  change (1-1/50)*L .a + 1/50*L .c ≤ L .a ∧ L .a ≤ (1-1/50)*L .b + 1/50*L .c
  rw [show (1/50 : ℝ) = ↑(1/50 : ℚ) by norm_num]
  unfold L
  norm_cast
  decide +kernel

theorem short_unique {p : ℝ} (h : possible alt S p (S .a)) : p = 0 := by
  have gap : S .a < S .c := by unfold S; norm_cast; decide +kernel
  obtain ⟨hp,h',_⟩ := (exact_iff extremaS).mp h
  change (1-p)*S .a+p*S .c ≤ S .a at h'
  exact le_antisymm (by
    by_contra! a
    linarith only [h',mul_pos a (sub_pos.mpr gap)]) hp.1

theorem opposite :
    Better ⟨r,0,le_rfl⟩ ⟨s,0,le_rfl⟩ ∧
    Tighter alt S L (S .a) (S .a) (L .a) (L .a) := by
  refine ⟨stronger,?_⟩
  have yes : fits alt L (1/50) (L .a-0) (L .a+0) :=
    ⟨L .a,long_compatible,by simp,by simp⟩
  have no : ¬ fits alt S (1/50) (S .a-0) (S .a+0) := by
    simp only [sub_zero,add_zero]
    rintro ⟨m,hm,h,h'⟩
    rw [le_antisymm h' h] at hm
    exact (by norm_num : (1:ℝ)/50 ≠ 0) (short_unique hm)
  simpa only [sub_zero,add_zero] using
    at_boundary extremaL extremaS (x := .a) le_rfl le_rfl yes no

assert_kernel_only opposite
assert_kernel_only extremaL
assert_kernel_only extremaS
assert_kernel_only stronger
assert_kernel_only long_compatible
assert_kernel_only short_unique
end Chair

assert_kernel_only split_gap
assert_kernel_only pure_fit
assert_kernel_only at_boundary
end
end TetraStereo.Engine.RingContactReplay
