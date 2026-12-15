import TetraStereo.KernelOnly
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Positive length windows and parallel composition

A window has rational endpoints and independent inclusion flags.
The measured quantity is an ordinary positive length. An empty
window is legal as data and fails the executable validity test.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge

structure Window where
  lo : ℚ
  hi : ℚ
  openLo : Bool
  openHi : Bool
  deriving Repr, DecidableEq

namespace Window

def closed (a b : ℚ) : Window := ⟨a,b,false,false⟩
def exactly (a : ℚ) := closed a a
def opened (a b : ℚ) : Window := ⟨a,b,true,true⟩

def Holds (w : Window) (r : ℝ) :=
  0 < r ∧ (if w.openLo then (w.lo : ℝ) < r else (w.lo : ℝ) ≤ r) ∧
    (if w.openHi then r < (w.hi : ℝ) else r ≤ (w.hi : ℝ))

def valid (w : Window) : Bool :=
  decide (0 < w.hi ∧ (w.lo < w.hi ∨ (w.lo = w.hi ∧ w.openLo = false ∧ w.openHi = false)))

variable {u v w : Window} {r s d : ℝ}

theorem Holds.lower (h : w.Holds r) : (w.lo : ℝ) ≤ r := by
  have e := h.2.1
  split at e
  · exact e.le
  exact e

theorem Holds.upper (h : w.Holds r) : r ≤ (w.hi : ℝ) := by
  have e := h.2.2
  split at e
  · exact e.le
  exact e

theorem Holds.valid (h : w.Holds r) : w.valid = true := by
  rw [Window.valid,decide_eq_true_eq]
  have e : (w.lo : ℝ) ≤ w.hi := h.lower.trans h.upper
  refine ⟨by exact_mod_cast h.1.trans_le h.upper,?_⟩
  rcases e.eq_or_lt with eq|lt
  · right
    refine ⟨by exact_mod_cast eq,?_,?_⟩
    · cases f : w.openLo with
      | false => rfl
      | true =>
        have a := h.2.1
        rw [f,if_pos rfl,eq] at a
        exact (h.upper.not_gt a).elim
    cases f : w.openHi with
    | false => rfl
    | true =>
      have a := h.2.2
      rw [f,if_pos rfl,← eq] at a
      exact (h.lower.not_gt a).elim
  exact Or.inl (by exact_mod_cast lt)

theorem valid_real : w.valid = true ↔
    0 < (w.hi : ℝ) ∧ ((w.lo : ℝ) < w.hi ∨
      ((w.lo : ℝ) = w.hi ∧ w.openLo = false ∧ w.openHi = false)) := by
  rw [valid,decide_eq_true_eq]
  norm_cast

theorem interior (ha : 0 < r) (hl : (w.lo : ℝ) < r) (hh : r < (w.hi : ℝ)) :
    w.Holds r := by
  exact ⟨ha,by split <;> first | exact hl | exact hl.le,
    by split <;> first | exact hh | exact hh.le⟩

theorem valid_iff : w.valid = true ↔ ∃ r, w.Holds r := by
  refine ⟨fun h => ?_,fun ⟨_,e⟩ => e.valid⟩
  rcases valid_real.mp h with ⟨hh,hl|⟨eq,l,u⟩⟩
  · obtain ⟨x,hx,xh⟩ := exists_between (max_lt hl hh)
    exact ⟨x,interior (lt_of_le_of_lt (le_max_right _ _) hx)
      (lt_of_le_of_lt (le_max_left _ _) hx) xh⟩
  exact ⟨w.hi,by simp [Holds,l,u,eq,hh]⟩

theorem exactly_iff {a : ℚ} : (exactly a).Holds r ↔ 0 < r ∧ r = a := by
  simp [Holds,exactly,closed,← le_antisymm_iff,eq_comm]

theorem opened_iff {a b : ℚ} : (opened a b).Holds r ↔ 0 < r ∧ a < r ∧ r < b := by
  simp [Holds,opened]

def meet (u v : Window) : Window :=
  ⟨max u.lo v.lo,min u.hi v.hi,
    if u.lo < v.lo then v.openLo else if v.lo < u.lo then u.openLo else u.openLo || v.openLo,
    if u.hi < v.hi then u.openHi else if v.hi < u.hi then v.openHi else u.openHi || v.openHi⟩

private theorem meet_lo (u v : Window) (r : ℝ) :
    (if (u.meet v).openLo then ((u.meet v).lo : ℝ) < r else ((u.meet v).lo : ℝ) ≤ r) ↔
    (if u.openLo then (u.lo : ℝ) < r else (u.lo : ℝ) ≤ r) ∧
    (if v.openLo then (v.lo : ℝ) < r else (v.lo : ℝ) ≤ r) := by
  rcases lt_trichotomy u.lo v.lo with h|h|h
  · have e : (u.lo : ℝ) < v.lo := by exact_mod_cast h
    simp only [meet,max_eq_right h.le,if_pos h]
    symm; apply and_iff_right_of_imp; split_ifs <;> intro <;> linarith
  · cases e : u.openLo <;> cases f : v.openLo <;> simp [meet,h,e,f] <;> exact le_of_lt
  have e : (v.lo : ℝ) < u.lo := by exact_mod_cast h
  simp only [meet,max_eq_left h.le,if_neg h.not_gt,if_pos h]
  symm; apply and_iff_left_of_imp; split_ifs <;> intro <;> linarith

private theorem meet_hi (u v : Window) (r : ℝ) :
    (if (u.meet v).openHi then r < ((u.meet v).hi : ℝ) else r ≤ ((u.meet v).hi : ℝ)) ↔
    (if u.openHi then r < (u.hi : ℝ) else r ≤ (u.hi : ℝ)) ∧
    (if v.openHi then r < (v.hi : ℝ) else r ≤ (v.hi : ℝ)) := by
  rcases lt_trichotomy u.hi v.hi with h|h|h
  · have e : (u.hi : ℝ) < v.hi := by exact_mod_cast h
    simp only [meet,min_eq_left h.le,if_pos h]
    symm; apply and_iff_left_of_imp; split_ifs <;> intro <;> linarith
  · cases e : u.openHi <;> cases f : v.openHi <;> simp [meet,h,e,f] <;> exact le_of_lt
  have e : (v.hi : ℝ) < u.hi := by exact_mod_cast h
  simp only [meet,min_eq_right h.le,if_neg h.not_gt,if_pos h]
  symm; apply and_iff_right_of_imp; split_ifs <;> intro <;> linarith

theorem meet_iff : (u.meet v).Holds r ↔ u.Holds r ∧ v.Holds r := by
  rw [Holds,meet_lo,meet_hi,Holds,Holds]
  exact ⟨fun ⟨p,⟨l,m⟩,b,c⟩ => ⟨⟨p,l,b⟩,p,m,c⟩,fun ⟨⟨p,l,b⟩,_,m,c⟩ => ⟨p,⟨l,m⟩,b,c⟩⟩

assert_kernel_only Holds.lower
assert_kernel_only Holds.upper
assert_kernel_only Holds.valid
assert_kernel_only valid_iff
assert_kernel_only exactly_iff
assert_kernel_only opened_iff
assert_kernel_only meet_iff

end Window
end TetraStereo.Combinatorics.Universal.Hinge
