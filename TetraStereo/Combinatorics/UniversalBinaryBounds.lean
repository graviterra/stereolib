import TetraStereo.Combinatorics.UniversalStereo

/-!
# One interval per measurement, regardless of the number of readings

The strict endpoint wins ties. An empty intersection is retained literally.
Lower and upper endpoints are dealt with by a common lower-cut operation.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open UniversalStereo UniversalCarbon HexagonStrip

structure Cut where
  point : Option ℚ
  strict : Bool

namespace Cut

def accepts (c : Cut) (z : ℝ) : Prop :=
  match c.point with
  | none => True
  | some q => if c.strict then (q:ℝ) < z else (q:ℝ) ≤ z

def meet (a b : Cut) : Cut :=
  match a.point, b.point with
  | none, _ => b
  | _, none => a
  | some x, some y =>
    if x < y then b else if y < x then a else ⟨some x,a.strict || b.strict⟩

private theorem weaker {x y : ℚ} (h : x < y) (s t : Bool) (z : ℝ) :
    (Cut.mk (some y) t).accepts z → (Cut.mk (some x) s).accepts z := by
  have e : (x:ℝ) < y := by exact_mod_cast h
  cases s <;> cases t <;> simp [accepts] <;> intro <;> linarith

theorem meet_iff (a b : Cut) (z : ℝ) :
    (meet a b).accepts z ↔ a.accepts z ∧ b.accepts z := by
  obtain ⟨_|x,s⟩ := a
  · simp [meet,accepts]
  obtain ⟨_|y,t⟩ := b
  · simp [meet,accepts]
  rcases lt_trichotomy x y with h|h|h
  · simp only [meet,if_pos h]
    exact (and_iff_right_of_imp (weaker h s t z)).symm
  · subst y
    cases s <;> cases t <;> simp [meet,accepts] <;> exact le_of_lt
  · simp only [meet,if_neg h.not_gt,if_pos h]
    exact (and_iff_left_of_imp (weaker h t s z)).symm

end Cut

def lo (b : Band) : Cut := ⟨b.lower,b.openLeft⟩
def hi (b : Band) : Cut := ⟨b.upper.map Neg.neg,b.openRight⟩
def intersect (a b : Band) : Band :=
  let l := (lo a).meet (lo b)
  let u := (hi a).meet (hi b)
  ⟨l.point,u.point.map Neg.neg,l.strict,u.strict⟩

theorem contains_iff (b : Band) (z : ℝ) :
    b.contains z ↔ (lo b).accepts z ∧ (hi b).accepts (-z) := by
  obtain ⟨l,u,s,t⟩ := b
  cases l <;> cases u <;> simp [lo,hi,Cut.accepts,Band.contains]

theorem intersect_iff (a b : Band) (z : ℝ) :
    (intersect a b).contains z ↔ a.contains z ∧ b.contains z := by
  have h : hi (intersect a b) = (hi a).meet (hi b) := by
    unfold intersect
    generalize (hi a).meet (hi b) = u
    obtain ⟨_|x,t⟩ := u <;> simp [hi]
  rw [contains_iff,h,show lo (intersect a b) = (lo a).meet (lo b) from rfl,
    Cut.meet_iff,Cut.meet_iff,contains_iff,contains_iff]
  exact and_and_and_comm ..

def tight : List Band → Band
  | [] => {}
  | b::bs => intersect b (tight bs)

theorem tight_iff (bs : List Band) (z : ℝ) :
    (tight bs).contains z ↔ ∀ b ∈ bs, b.contains z := by
  induction bs with
  | nil => simp [tight,Band.contains]
  | cons b bs ih => simp [tight,intersect_iff,ih]

assert_kernel_only Cut.meet_iff
assert_kernel_only tight_iff
end TetraStereo.Combinatorics.Universal.Binary
