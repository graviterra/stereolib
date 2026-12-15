import TetraStereo.Combinatorics.UniversalGuardCage
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# A missing arc invisible to all rational length pairs

All inputs are ordinary lengths. Squaring maps the forbidden arc to
a line segment. The strict bend condition makes that entire segment
unavailable. A descent modulo three shows that it contains no pair of
squares of rational numbers, even though it separates the two corners.
-/
namespace TetraStereo.Combinatorics.Universal.Guard.Cage
open Set

private theorem three {a b c : ℤ} (h : a^2 + b^2 = 3*c) : (3:ℤ) ∣ a ∧ (3:ℤ) ∣ b := by
  have mod3 : ∀ x y : ZMod 3, x^2 + y^2 = 0 → x = 0 ∧ y = 0 := by decide
  have e := congrArg (fun z : ℤ => (z : ZMod 3)) h
  simp only [Int.cast_add,Int.cast_pow,Int.cast_mul,show ((3:ℤ) : ZMod 3) = 0 by decide,
    zero_mul] at e
  obtain ⟨ha,hb⟩ := mod3 _ _ e
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hb⟩

theorem descent (n : ℕ) (hn : 0 < n) (a b : ℤ) : a^2 + b^2 ≠ 3*(n:ℤ)^2 := by
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    intro h
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := three h
    have eq : (n:ℤ)^2 + (0:ℤ)^2 = 3*(x^2+y^2) := by linarith
    have m : 3 ∣ n := by exact_mod_cast (three eq).1
    obtain ⟨k,rfl⟩ := m
    refine ih k (by omega) (by omega) x y ?_
    push_cast at eq
    linarith only [eq]

theorem no_rational (x y : ℚ) : x^2 + y^2 ≠ 3 := by
  intro h
  have hx := x.den_pos
  have hy := y.den_pos
  apply descent (x.den*y.den) (Nat.mul_pos hx hy)
    (x.num*y.den) (y.num*x.den)
  have dx : (x.den : ℚ) ≠ 0 := (Nat.cast_pos.mpr hx).ne'
  have dy : (y.den : ℚ) ≠ 0 := (Nat.cast_pos.mpr hy).ne'
  have e : (x.num : ℚ)^2 * y.den^2 + (y.num : ℚ)^2 * x.den^2 =
      3*(x.den*y.den : ℚ)^2 := by
    rw [← Rat.num_div_den x,← Rat.num_div_den y] at h
    field_simp at h
    linarith only [h]
  rw [mul_pow,mul_pow]
  exact_mod_cast e

noncomputable def band := Icc (6/5 : ℝ) (5/4)
def accepts (p : ℝ × ℝ) := Admits (p.1^2) (p.2^2)

theorem squared {x : ℝ} (h : x ∈ band) : x^2 ∈ Icc (36/25 : ℝ) (25/16) := by
  rcases h with ⟨l,r⟩
  constructor <;> nlinarith

theorem in_box {x y : ℝ} (hx : x ∈ band) (hy : y ∈ band) :
    Admits (x^2) (y^2) ↔ x^2 + y^2 ≠ 3 := by
  have window (t : ℝ) (ht : t ∈ band) : Window (t^2) := by
    obtain ⟨a,b⟩ := squared ht
    constructor <;> linarith
  rw [exact_iff,and_iff_right (window x hx),and_iff_right (window y hy)]

theorem rational (x y : ℚ) (hx : (x:ℝ) ∈ band) (hy : (y:ℝ) ∈ band) :
    Admits ((x:ℝ)^2) ((y:ℝ)^2) := by
  rw [in_box hx hy]
  exact_mod_cast no_rational x y

theorem roots {a : ℝ} (h : a ∈ Icc (36/25 : ℝ) (25/16)) :
    Real.sqrt a ∈ band ∧ Real.sqrt a ^ 2 = a := by
  obtain ⟨l,r⟩ := h
  exact ⟨⟨Real.le_sqrt_of_sq_le (by linarith),
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)⟩,Real.sq_sqrt (by linarith)⟩

theorem arc {a : ℝ} (h : a ∈ Icc (36/25 : ℝ) (39/25)) :
    Real.sqrt a ∈ band ∧ Real.sqrt (3-a) ∈ band ∧
      ¬ Admits (Real.sqrt a ^ 2) (Real.sqrt (3-a) ^ 2) := by
  obtain ⟨l,r⟩ := h
  obtain ⟨hx,x⟩ := roots (a:=a) ⟨l,by linarith⟩
  obtain ⟨hy,y⟩ := roots (a:=3-a) ⟨by linarith,by linarith⟩
  exact ⟨hx,hy,fun q => (in_box hx hy).mp q (by linarith)⟩

theorem middle : Real.sqrt (3/2) ∈ band ∧ ¬ Admits (3/2) (3/2) := by
  exact ⟨(roots (a:=3/2) ⟨by norm_num,by norm_num⟩).1,
    fun q => (exact_iff.mp q).2.2 (by norm_num)⟩

noncomputable def squareSum (p : ℝ × ℝ) : ℝ := p.1^2 + p.2^2

theorem separates {p q : ℝ × ℝ} (hp : squareSum p < 3) (hq : 3 < squareSum q) :
    ¬ JoinedIn {z | accepts z} p q := by
  rintro ⟨γ,hγ⟩
  have con : Continuous (squareSum ∘ γ) :=
    ((γ.continuous.fst.pow 2).add (γ.continuous.snd.pow 2))
  obtain ⟨t,e⟩ := intermediate_value_univ 0 1 con
    (show (3:ℝ) ∈ Icc ((squareSum ∘ γ) 0) ((squareSum ∘ γ) 1) from
      ⟨by simpa using hp.le,by simpa using hq.le⟩)
  exact (exact_iff.mp (hγ t)).2.2 e

theorem corners : accepts (6/5,6/5) ∧ accepts (5/4,5/4) ∧
    ¬ JoinedIn {z | accepts z} (6/5,6/5) (5/4,5/4) := by
  refine ⟨?_,?_,separates (by norm_num [squareSum]) (by norm_num [squareSum])⟩ <;>
    norm_num [accepts,exact_iff,Window]

noncomputable def allowed := {z : ℝ × ℝ | z.1 ∈ band ∧ z.2 ∈ band ∧ accepts z}

private theorem nonnegative {x : ℝ} (h : x ∈ band) : 0 ≤ x :=
  le_trans (by norm_num : (0:ℝ) ≤ 6/5) h.1

theorem missing_iff {x y : ℝ} (hx : x ∈ band) (hy : y ∈ band) :
    ¬ Admits (x^2) (y^2) ↔ ∃ a ∈ Icc (36/25 : ℝ) (39/25),
      x = Real.sqrt a ∧ y = Real.sqrt (3-a) := by
  constructor
  · rw [in_box hx hy,not_ne_iff]
    intro e
    refine ⟨x^2,⟨(squared hx).1,by linarith only [e,(squared hy).1]⟩,
      (Real.sqrt_sq (nonnegative hx)).symm,?_⟩
    rw [show 3-x^2 = y^2 by linarith,Real.sqrt_sq (nonnegative hy)]
  rintro ⟨a,ha,rfl,rfl⟩
  exact (arc ha).2.2

/-- Interpolate squared distances, then take the positive square roots.
This is a path in length space, with a realization at each parameter. -/
theorem components {p q : ℝ × ℝ} (hp : p ∈ allowed) (hq : q ∈ allowed) :
    JoinedIn allowed p q ↔ (squareSum p < 3 ↔ squareSum q < 3) := by
  have pn : squareSum p ≠ 3 := (exact_iff.mp hp.2.2).2.2
  have qn : squareSum q ≠ 3 := (exact_iff.mp hq.2.2).2.2
  constructor
  · intro h
    have all : JoinedIn {z | accepts z} p q := h.mono (fun _ hz => hz.2.2)
    exact ⟨fun l => qn.lt_or_gt.resolve_right (fun r => separates l r all),
      fun l => pn.lt_or_gt.resolve_right (fun r => separates l r all.symm)⟩
  intro h
  let f (t : ℝ) := (Real.sqrt ((1-t)*p.1^2 + t*q.1^2),
    Real.sqrt ((1-t)*p.2^2 + t*q.2^2))
  refine JoinedIn.ofLine (f:=f) (by unfold f; fun_prop) ?_ ?_ ?_
  · simp [f,Real.sqrt_sq (nonnegative hp.1),Real.sqrt_sq (nonnegative hp.2.1)]
  · simp [f,Real.sqrt_sq (nonnegative hq.1),Real.sqrt_sq (nonnegative hq.2.1)]
  rintro _ ⟨t,ht,rfl⟩
  have a := sub_nonneg.mpr ht.2
  have b := ht.1
  have c : (1-t)+t = 1 := sub_add_cancel 1 t
  have mix {x y : ℝ} (hx : x ∈ band) (hy : y ∈ band) :
      (1-t)*x^2 + t*y^2 ∈ Icc (36/25 : ℝ) (25/16) :=
    convex_Icc (𝕜:=ℝ) _ _ (squared hx) (squared hy) a b c
  obtain ⟨px,ex⟩ := roots (mix hp.1 hq.1)
  obtain ⟨py,ey⟩ := roots (mix hp.2.1 hq.2.1)
  refine ⟨px,py,(in_box px py).mpr ?_⟩
  rw [ex,ey,show (1-t)*p.1^2 + t*q.1^2 + ((1-t)*p.2^2 + t*q.2^2) =
    (1-t)*squareSum p + t*squareSum q by unfold squareSum; ring]
  rcases pn.lt_or_gt with l|r
  · exact ne_of_lt (convex_Iio (𝕜:=ℝ) (3:ℝ) l (h.mp l) a b c)
  have s := qn.lt_or_gt.resolve_left (fun l => (h.mpr l).not_ge r.le)
  exact ne_of_gt (convex_Ioi (𝕜:=ℝ) (3:ℝ) r s a b c)

assert_kernel_only descent
assert_kernel_only no_rational
assert_kernel_only squared
assert_kernel_only in_box
assert_kernel_only rational
assert_kernel_only roots
assert_kernel_only arc
assert_kernel_only middle
assert_kernel_only separates
assert_kernel_only corners
assert_kernel_only missing_iff
assert_kernel_only components
end TetraStereo.Combinatorics.Universal.Guard.Cage
