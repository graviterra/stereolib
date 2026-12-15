import TetraStereo.Combinatorics.UniversalContactIdentity

/-!
# A forbidden circle with five sites

The first three sites are the base B,C,A, the last two X,Y.
The four distances from B and C to the tips are unit. The tips
are strictly on opposite sides of the equilateral base.
-/
namespace TetraStereo.Combinatorics.Universal.Guard.Cage
open HexagonStrip Flip Flip.Fan
open scoped InnerProductSpace
abbrev Site := Fin 3 ⊕ Bool
abbrev B : Site := .inl 0
abbrev C : Site := .inl 1
abbrev A : Site := .inl 2
abbrev X : Site := .inr true
abbrev Y : Site := .inr false
abbrev Drawing := Site → V

def Pair (a b : ℝ) (p : Drawing) :=
  Function.Injective p ∧
    Fits 1 a (p ∘ cell true) ∧ Fits 1 b (p ∘ cell false) ∧
    0 < orient (p ∘ cell true) ∧ orient (p ∘ cell false) < 0

noncomputable def cosB (p : Drawing) := ⟪p X - p B,p Y - p B⟫_ℝ
def Window (a : ℝ) := 0 < a ∧ a < 3
def Admits (a b : ℝ) := ∃ p, Pair a b p ∧ -1/2 < cosB p

variable {a b : ℝ} {p : Drawing}

theorem limits {x : ℝ} {q : Flip.Pose} (h : Fits 1 x q) (ne : orient q ≠ 0) :
    Window x := by
  have pos := sq_pos_of_ne_zero ne
  constructor
  · nlinarith only [h.det,pos,sq_nonneg x]
  nlinarith only [h.det,pos,sq_nonneg (3-x)]

theorem Pair.windows (h : Pair a b p) : Window a ∧ Window b :=
  ⟨limits h.2.1 h.2.2.2.1.ne',limits h.2.2.1 h.2.2.2.2.ne⟩

theorem pair_iff : (∃ p, Pair a b p) ↔ Window a ∧ Window b := by
  constructor
  · exact fun ⟨_,h⟩ => h.windows
  rintro ⟨ha,hb⟩
  let k (i : Bool) : ℝ := if i then a else b
  have pos : ∀ i, 0 < k i := by rintro (_|_); exact hb.1; exact ha.1
  have strict : ∀ i, 1 < 4 - k i := by
    rintro (_|_)
    · change 1 < 4-b; linarith [hb.2]
    · change 1 < 4-a; linarith [ha.2]
  obtain ⟨p,inj,h⟩ := marked_distinct (k:=k) (b:=id) (by norm_num : (0:ℝ) < 1)
    pos (fun i => (strict i).le) (fun i _ _ _ => strict i) (fun _ _ ne _ => ne)
  have ne (i : Bool) := mt ((h i).1.flat_iff (by norm_num) (pos i)).mp (strict i).ne
  exact ⟨p,inj,(h true).1,(h false).1,lt_of_le_of_ne (h true).2 (Ne.symm (ne true)),
    lt_of_le_of_ne (h false).2 (ne false)⟩

noncomputable def T (a b : ℝ) := a*b + (3-a)*(3-b)
noncomputable def Q (p : Drawing) := -8 * orient (p ∘ cell true) * orient (p ∘ cell false)

theorem Pair.sign (h : Pair a b p) : 0 < Q p :=
  mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) h.2.2.2.1) h.2.2.2.2

theorem Pair.metric (h : Pair a b p) : ‖p X - p Y‖^2 = 2 - 2*cosB p := by
  have x : ‖p B - p X‖^2 = 1 := h.2.1.2.2.2.1
  have y : ‖p B - p Y‖^2 = 1 := h.2.2.1.2.2.2.1
  have e := norm_sub_sq_real (p X - p B) (p Y - p B)
  rw [sub_sub_sub_cancel_right,norm_sub_rev _ (p B),x,norm_sub_rev (p Y) (p B),y] at e
  change _ = 1 - 2*cosB p + 1 at e
  linarith

theorem Pair.contact (h : Pair a b p) :
    T a b - Q p = 6 * (cosB p + 1/2) := by
  have e := pair_identity h.2.1 h.2.2.1
  rw [h.metric] at e
  unfold T Q
  linarith only [e]

theorem Pair.factor (h : Pair a b p) :
    (T a b - Q p) * (T a b + Q p) = 9 * (a+b-3)^2 := by
  rw [mul_comm,← sq_sub_sq,T,Q,mul_pow,mul_pow,h.2.1.det,h.2.2.1.det]
  ring

theorem Pair.denom (h : Pair a b p) : 0 < T a b + Q p := by
  obtain ⟨⟨l,r⟩,⟨u,v⟩⟩ := h.windows
  exact add_pos (add_pos (mul_pos l u) (mul_pos (sub_pos.mpr r) (sub_pos.mpr v))) h.sign

theorem Pair.margin (h : Pair a b p) :
    cosB p + 1/2 = 3*(a+b-3)^2 / (2*(T a b + Q p)) := by
  rw [eq_div_iff (mul_pos (by norm_num) h.denom).ne']
  have e := h.factor
  rw [h.contact] at e
  linarith only [e]

theorem Pair.test (h : Pair a b p) : -1/2 < cosB p ↔ a+b ≠ 3 := by
  have e : -1/2 < cosB p ↔ 0 < cosB p + 1/2 := by constructor <;> intro m <;> linarith
  rw [e,h.margin,div_pos_iff_of_pos_right (mul_pos (by norm_num) h.denom),
    mul_pos_iff_of_pos_left (by norm_num),sq_pos_iff,sub_ne_zero]

theorem exact_iff : Admits a b ↔ Window a ∧ Window b ∧ a+b ≠ 3 := by
  constructor
  · rintro ⟨p,h,t⟩
    exact ⟨h.windows.1,h.windows.2,h.test.mp t⟩
  rintro ⟨s,t,ne⟩
  obtain ⟨p,h⟩ := pair_iff.mpr ⟨s,t⟩
  exact ⟨p,h,h.test.mpr ne⟩

assert_kernel_only pair_iff
assert_kernel_only Pair.contact
assert_kernel_only Pair.factor
assert_kernel_only Pair.margin
assert_kernel_only Pair.test
assert_kernel_only exact_iff
end TetraStereo.Combinatorics.Universal.Guard.Cage
