import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic certificates for the affine chart of K₂,₃ with two strict hubs.
For B=h A+x Uᵢ+y Uⱼ+z Uₖ we test contact between A Uᵢ and B Uⱼ. -/
namespace MarkedBicyclopentane

/-- Equality of two points of the closed disjoint spokes in the affine frame. -/
def Contact (h x y z : ℝ) : Prop :=
  ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    1-t = (1-s)*h ∧ t = (1-s)*x ∧ 0 = (1-s)*y+s ∧ 0 = (1-s)*z

theorem spoke_contact {h x y z : ℝ} (hh : 0 < h) (unit : h+x+y+z = 1) :
    Contact h x y z ↔ z = 0 ∧ 0 ≤ x ∧ y ≤ 0 := by
  constructor
  · rintro ⟨s,t,hs,hs',ht,_,_,hx,hy,hz⟩
    have h1 : 0 < 1-s := by
      by_contra! bad
      have : s = 1 := by linarith
      rw [this] at hy
      norm_num at hy
    have hz' : z = 0 := (mul_eq_zero.mp hz.symm).resolve_left h1.ne'
    refine ⟨hz', ?_, ?_⟩
    · by_contra! bad
      linarith [mul_neg_of_pos_of_neg h1 bad]
    · by_contra! bad
      linarith [mul_pos h1 bad]
  · rintro ⟨rfl,hx,hy⟩
    have hd : 0 < 1-y := by linarith
    refine ⟨-y/(1-y), x/(1-y), div_nonneg (neg_nonneg.mpr hy) hd.le,
      (div_le_one hd).mpr (by linarith), div_nonneg hx hd.le,
      (div_le_one hd).mpr (by linarith), ?_, ?_, ?_, ?_⟩ <;>
      field_simp [ne_of_gt hd] <;> linarith

def TwoPositive (x y z : ℝ) : Prop :=
  (0 < x ∧ 0 < y) ∨ (0 < x ∧ 0 < z) ∨ (0 < y ∧ 0 < z)

def ContactSomeOrder (h x y z : ℝ) : Prop :=
  Contact h x y z ∨ Contact h x z y ∨ Contact h y x z ∨
  Contact h y z x ∨ Contact h z x y ∨ Contact h z y x

/-- Exactly the two signs of the median avoid all nonincident edge contacts. -/
theorem embedded_iff {h x y z : ℝ} (hh : 0 < h) (unit : h+x+y+z = 1) :
    ¬ ContactSomeOrder h x y z ↔ TwoPositive x y z ∨ TwoPositive (-x) (-y) (-z) := by
  unfold ContactSomeOrder TwoPositive
  simp only [spoke_contact hh (show h+x+y+z = 1 by linarith),
    spoke_contact hh (show h+x+z+y = 1 by linarith),
    spoke_contact hh (show h+y+x+z = 1 by linarith),
    spoke_contact hh (show h+y+z+x = 1 by linarith),
    spoke_contact hh (show h+z+x+y = 1 by linarith),
    spoke_contact hh (show h+z+y+x = 1 by linarith)]
  rcases lt_trichotomy x 0 with hx | hx | hx <;>
    rcases lt_trichotomy y 0 with hy | hy | hy <;>
    rcases lt_trichotomy z 0 with hz | hz | hz <;>
    simp_all [le_of_lt, ne_of_gt, ne_of_lt, not_le_of_gt, not_lt_of_ge]

def blend (t a u : ℝ) := (1-t)*a+t*u

private theorem blend_pos {a u t : ℝ} (ha : 0 < a) (hu : 0 < u)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 < blend t a u := by
  unfold blend
  rcases eq_or_lt_of_le ht with h | h
  · simp [← h, ha]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ha.le) (mul_pos h hu)

/-- Two positive coordinates stay positive when moving toward any positive
diagonal point. Replacing all signs gives the negative chamber. -/
theorem blend_majority {x y z u t : ℝ} (hs : TwoPositive x y z)
    (hu : 0 < u) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    TwoPositive (blend t x u) (blend t y u) (blend t z u) := by
  rcases hs with ⟨hx,hy⟩ | ⟨hx,hz⟩ | ⟨hy,hz⟩
  · exact Or.inl ⟨blend_pos hx hu ht ht', blend_pos hy hu ht ht'⟩
  · exact Or.inr (Or.inl ⟨blend_pos hx hu ht ht', blend_pos hz hu ht ht'⟩)
  · exact Or.inr (Or.inr ⟨blend_pos hy hu ht ht', blend_pos hz hu ht ht'⟩)

/-- The same-side half-space is preserved along the full contraction. -/
theorem blend_height {x y z u t : ℝ} (hh : x+y+z < 1) (hdiag : 3*u < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    blend t x u + blend t y u + blend t z u < 1 := by
  have h := blend_pos (sub_pos.mpr hh) (sub_pos.mpr hdiag) ht ht'
  unfold blend at *
  linarith

end MarkedBicyclopentane
