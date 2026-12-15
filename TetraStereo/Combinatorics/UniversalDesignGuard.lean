import TetraStereo.Combinatorics.UniversalDesignCorner

/-!
# Polynomial suppression of the inactive part of the manufacturing box

One extra private real can annul all residuals unless every pair
saturates and every universal input is interior. At that face the
guard is nonzero for every value of the private real.
-/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.Design.Corner
open Alternation Tolerance
variable {I J Z : Type} [Fintype I] [Fintype J] (u : Pins I J → ℝ)

def slack := ∑ i, (1 - 2*(A u i - B u i))
def ends := ∏ j, ((4*S u j - 5)*(7 - 4*S u j))
def guard (w : ℝ) := ends u * (2 - w*slack u)

omit [Fintype J] in
theorem saturated (h : allowed u) :
    slack u = 0 ↔ ∀ i, A u i - B u i = 1/2 := by
  have nn (i : I) (_ : i ∈ Finset.univ) : 0 ≤ 1 - 2*(A u i - B u i) := by
    linarith [(h.1 i).2.2.2.2.1]
  rw [slack,Finset.sum_eq_zero_iff_of_nonneg nn]
  exact ⟨fun f i => by linarith [f i (Finset.mem_univ i)],
    fun g i _ => by linarith [g i]⟩

omit [Fintype I] in
theorem interior (h : allowed u) : ends u ≠ 0 ↔ ∀ j, middle (S u j) := by
  rw [ends,Finset.prod_ne_zero_iff]
  constructor
  · intro f j
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp (f j (Finset.mem_univ j))
    obtain ⟨c,d⟩ := h.2 j
    constructor <;> by_contra e
    · apply a; linarith
    · apply b; linarith
  intro f j _
  exact mul_ne_zero (by linarith [(f j).1]) (by linarith [(f j).2])

theorem guard_iff (h : allowed u) :
    (∀ w, guard u w ≠ 0) ↔ active u := by
  rw [active,← saturated u h,← interior u h]
  constructor
  · intro g
    refine ⟨?_,(mul_ne_zero_iff.mp (g 0)).1⟩
    by_contra ne
    apply g (2/slack u)
    rw [guard,div_mul_cancel₀ _ ne,sub_self,mul_zero]
  rintro ⟨e,f⟩ w
  rw [guard,e,mul_zero,sub_zero]
  exact mul_ne_zero f (by norm_num)

def residual (v x : ℝ) := x * (2*v - 5) * (7 - 2*v) - 2*((2*v-5) - (7-2*v))

theorem residual_iff {v x : ℝ} (a : 5/2 < v) (b : v < 7/2) :
    residual v x = 0 ↔ chart (v - 3/2) x := by
  rw [residual,chart]
  constructor
  · intro h
    exact ⟨by linarith,by linarith,by linarith⟩
  exact fun h => by linarith [h.2.2]

variable (p : (I → ℝ) → (J → ℝ) → Z → ℝ)
def gated :=
  allowed u ∧ ∃ (x : I → ℝ) (y : J → ℝ) (z : Z) (w : ℝ),
    guard u w * p x y z = 0 ∧
    (∀ i, guard u w * residual (A u i + B u i) (x i) = 0) ∧
    (∀ j, guard u w * residual (2*S u j) (y j) = 0)

theorem gated_iff [Nonempty Z] :
    gated u p ↔ accepts (fun x y z => p x y z = 0) u := by
  have cx (h : allowed u) (a : active u) (i : I) (x : ℝ) :
      residual (A u i + B u i) x = 0 ↔ chart (A u i + B u i - 3/2) x := by
    have q := h.1 i
    unfold twin at q
    exact residual_iff (by linarith [a.1 i]) (by linarith [a.1 i])
  have cy (a : active u) (j : J) (y : ℝ) :
      residual (2*S u j) y = 0 ↔ chart (2*S u j - 3/2) y :=
    residual_iff (by linarith [(a.2 j).1]) (by linarith [(a.2 j).2])
  constructor
  · rintro ⟨h,x,y,z,w,e,f,g⟩
    refine ⟨h,fun a => ?_⟩
    have ne := (guard_iff u h).mpr a w
    exact ⟨x,y,fun i => (cx h a i _).mp ((mul_eq_zero.mp (f i)).resolve_left ne),
      fun j => (cy a j _).mp ((mul_eq_zero.mp (g j)).resolve_left ne),
      z,(mul_eq_zero.mp e).resolve_left ne⟩
  rintro ⟨h,f⟩
  refine ⟨h,?_⟩
  by_cases a : active u
  · obtain ⟨x,y,xh,yh,z,e⟩ := f a
    exact ⟨x,y,z,0,by rw [e,mul_zero],fun i => by rw [(cx h a i _).mpr (xh i),mul_zero],
      fun j => by rw [(cy a j _).mpr (yh j),mul_zero]⟩
  rw [← guard_iff u h] at a
  push Not at a
  obtain ⟨w,e⟩ := a
  exact ⟨fun _ => 0,fun _ => 0,Classical.arbitrary Z,w,by simp [e]⟩

theorem fixed_radius [Nonempty Z] :
    (∃ c, Works (fun v => gated v p) c (1/4)) ↔ ∃ x, ∀ y, ∃ z, p x y z = 0 := by
  simp only [Works,gated_iff]
  exact sharp _

assert_kernel_only saturated
assert_kernel_only interior
assert_kernel_only guard_iff
assert_kernel_only residual_iff
assert_kernel_only gated_iff
assert_kernel_only fixed_radius

/-- One pair and arbitrarily many sliding lengths. Of the full closed
box, precisely the relative interior of one codimension-two face fails. -/
theorem missing_face (v : Pins Unit J → ℝ)
    (box : ∀ i, |v i - 3/2| ≤ 1/4) :
    ¬gated v (fun _ _ (_ : Unit) => 1) ↔
      A v () = 7/4 ∧ B v () = 5/4 ∧ ∀ j, middle (S v j) := by
  have a : |A v () - 3/2| ≤ 1/4 := box (.inl ())
  have b : |B v () - 3/2| ≤ 1/4 := box (.inr (.inl ()))
  have h : allowed v := by
    constructor
    · rintro ⟨⟩
      unfold twin
      repeat' first | constructor | linarith [abs_le.mp a,abs_le.mp b]
    intro j
    unfold S
    constructor <;> linarith [abs_le.mp (box (.inr (.inr j)))]
  have sat : (∀ i, A v i - B v i = 1/2) ↔ A v () = 7/4 ∧ B v () = 5/4 := by
    constructor
    · intro e
      constructor <;> linarith [abs_le.mp a,abs_le.mp b,e ()]
    rintro ⟨e,f⟩ ⟨⟩
    rw [e,f]
    norm_num
  rw [gated_iff,accepts,active,sat]
  simp [h,and_assoc]

assert_kernel_only missing_face
end TetraStereo.Combinatorics.Universal.Design.Corner
