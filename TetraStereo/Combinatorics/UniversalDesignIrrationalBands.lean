import TetraStereo.Combinatorics.UniversalContactIdentity

/-!
# Two strict bend windows on an equilateral fan

Use anchors B,C,A and tips X,Q,Y in that order. Every tip is a unit
distance from B and C. The shared variable s is the squared length AY.
The two inner products are cosines since their arms have length one.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Design

open HexagonStrip
open scoped InnerProductSpace

abbrev Drawing := Fin 3 ⊕ Fin 3 → V
abbrev Word := Fin 3 → Bool

noncomputable def lengths (s : ℝ) : Fin 3 → ℝ := ![1,25/9,s]

def Hand (b : Bool) (v : ℝ) : Prop := if b then 0 < v else v < 0

def Marked (s : ℝ) (b : Word) (p : Drawing) : Prop :=
  Function.Injective p ∧ ∀ i, Fits 1 (lengths s i) (p ∘ cell i) ∧
    Hand (b i) (orient (p ∘ cell i))

noncomputable def bend (p : Drawing) (i : Fin 3) : ℝ :=
  ⟪p (.inr i) - p (.inl 0), p (.inr 2) - p (.inl 0)⟫_ℝ

def Admits (s : ℝ) (b : Word) : Prop :=
  ∃ p, Marked s b p ∧ 0 < bend p 0 ∧ -(40/81) < bend p 1

variable {s : ℝ} {b : Word} {p : Drawing}

theorem Hand.ne {c : Bool} {v : ℝ} (h : Hand c v) : v ≠ 0 := by
  unfold Hand at h
  split at h
  · exact h.ne'
  exact h.ne

theorem Marked.range (h : Marked s b p) : 0 < s ∧ s < 3 := by
  have eq : orient (p ∘ cell 2) ^ 2 = 1*s*(4-1-s)/4 := (h.2 2).1.det
  have pos := sq_pos_of_ne_zero (h.2 2).2.ne
  have nn := sq_nonneg s
  constructor
  · nlinarith only [eq,pos,nn]
  nlinarith only [eq,pos,sq_nonneg (3-s)]

private theorem signed_cut {a c : Bool} {u v t : ℝ} (hu : Hand a u)
    (hv : Hand c v) (ht : 0 < t) :
    -t < 8*u*v ↔ a = c ∨ (8*u*v)^2 < t^2 := by
  have sign : 0 < 8*u*v ↔ a = c := by
    rw [mul_assoc,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 8),mul_pos_iff]
    cases a <;> cases c <;> simp [Hand] at hu hv ⊢ <;>
      simp [hu,hv,hu.not_gt,hv.not_gt,hv.le]
  by_cases h : a = c
  · simp [h, (neg_neg_of_pos ht).trans (sign.mpr h)]
  have neg := le_of_not_gt (mt sign.mp h)
  rw [or_iff_right h,← neg_sq (8*u*v),sq_lt_sq₀ (neg_nonneg.mpr neg) ht.le]
  constructor <;> intro d <;> linarith only [d]

theorem Marked.mixed (h : Marked s b p) (i : Fin 3) :
    3 * (lengths s i + s - (2 - 2*bend p i)) - 2*lengths s i*s =
      8 * orient (p ∘ cell i) * orient (p ∘ cell 2) := by
  have a : ‖p (.inl 0) - p (.inr i)‖^2 = 1 := (h.2 i).1.2.2.2.1
  have c : ‖p (.inl 0) - p (.inr 2)‖^2 = 1 := (h.2 2).1.2.2.2.1
  have eq := norm_sub_sq_real (p (.inr i) - p (.inl 0)) (p (.inr 2) - p (.inl 0))
  rw [sub_sub_sub_cancel_right,norm_sub_rev _ (p (.inl 0)),a,
    norm_sub_rev _ (p (.inl 0)),c] at eq
  change _ = 1 - 2*bend p i + 1 at eq
  rw [show (1:ℝ) - 2*bend p i + 1 = 2 - 2*bend p i by ring] at eq
  have d := pair_identity (h.2 i).1 (h.2 2).1
  rw [eq] at d
  simpa only [show (4:ℝ)-1 = 3 by norm_num,one_mul] using d

theorem Marked.first (h : Marked s b p) :
    0 < bend p 0 ↔ b 0 = b 2 ∨ s < 1/3 := by
  have hs := h.range.2
  have eq := h.mixed 0
  change 3 * (1 + s - (2 - 2*bend p 0)) - 2*1*s = _ at eq
  have test : 0 < bend p 0 ↔ -(3-s) <
      8 * orient (p ∘ cell 0) * orient (p ∘ cell 2) := by
    rw [← eq]
    constructor <;> intro e <;> linarith only [e]
  rw [test,signed_cut (h.2 0).2 (h.2 2).2 (sub_pos.mpr hs)]
  apply or_congr_right
  rw [mul_pow,mul_pow,(h.2 0).1.det,(h.2 2).1.det]
  have id : (3-s)^2 - 8^2*(1*1*(4-1-1)/4)*(1*s*(4-1-s)/4) =
      (3-s)*(3-9*s) := by ring
  rw [← sub_pos,show lengths s 0 = 1 from rfl,show lengths s 2 = s from rfl,
    id,mul_pos_iff_of_pos_left (sub_pos.mpr hs)]
  constructor <;> intro e <;> linarith only [e]

theorem Marked.second (h : Marked s b p) :
    -(40/81) < bend p 1 ↔ b 1 = b 2 ∨ s < 289/2187 ∨ 1/3 < s := by
  have hs := h.range.1
  have eq := h.mixed 1
  change 3 * (25/9 + s - (2 - 2*bend p 1)) - 2*(25/9)*s = _ at eq
  have test : -(40/81) < bend p 1 ↔ -((17+69*s)/27) <
      8 * orient (p ∘ cell 1) * orient (p ∘ cell 2) := by
    rw [← eq]
    constructor <;> intro e <;> linarith only [e]
  rw [test,signed_cut (h.2 1).2 (h.2 2).2 (by positivity)]
  apply or_congr_right
  rw [mul_pow,mul_pow,(h.2 1).1.det,(h.2 2).1.det]
  have id : ((17+69*s)/27)^2 - 8^2*(1*(25/9)*(4-1-25/9)/4)*(1*s*(4-1-s)/4) =
      (3*s-1)*(2187*s-289)/729 := by ring
  rw [← sub_pos,show lengths s 1 = 25/9 from rfl,show lengths s 2 = s from rfl,
    id,div_pos_iff_of_pos_right (by norm_num),mul_pos_iff]
  constructor
  · rintro (⟨a,_⟩|⟨_,d⟩)
    · right; linarith only [a]
    left; linarith only [d]
  rintro (e|e)
  · right; constructor <;> linarith only [e]
  left; constructor <;> linarith only [e]

assert_kernel_only Marked.range
assert_kernel_only Marked.mixed
assert_kernel_only Marked.first
assert_kernel_only Marked.second

end TetraStereo.Combinatorics.Universal.Flip.Fan.Design
