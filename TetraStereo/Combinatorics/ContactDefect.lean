import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # Propagating a defective plane through its cosets

Lift each binary word of a code to a ternary vector in a fixed real
subspace. An edge has three labels, its endpoints and their sum.
Their half-sum is again ternary. A defect means that this half-sum
has a support outside the code. The three edge half-sums around a
triangle recover the half-sum on its difference plane modulo lifts.
-/

namespace TetraStereo.Combinatorics.ContactDefect

abbrev Word (I : Type*) := I → ZMod 2
variable {I : Type*}

def Ternary (x : I → ℤ) := ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1
def mask (x : I → ℤ) : Word I := fun i => x i
def real (x : I → ℤ) : I → ℝ := fun i => x i

def Extra (V : Submodule ℝ (I → ℝ)) (C : AddSubgroup (Word I)) (w : Word I) :=
  w ∉ C ∧ ∃ x, Ternary x ∧ real x ∈ V ∧ mask x = w

structure Lifts (V : Submodule ℝ (I → ℝ)) (C : AddSubgroup (Word I))
    (X : Word I → I → ℤ) : Prop where
  tern : ∀ u ∈ C, Ternary (X u)
  mem : ∀ u ∈ C, real (X u) ∈ V
  reads : ∀ u ∈ C, mask (X u) = u

def edge (X : Word I → I → ℤ) (u v : Word I) (i : I) : ℤ :=
  (X u i + X v i + X (u+v) i) / 2

def Bad (C : AddSubgroup (Word I)) (X : Word I → I → ℤ) (u v : Word I) :=
  mask (edge X u v) ∉ C

variable {V : Submodule ℝ (I → ℝ)} {C : AddSubgroup (Word I)}
  {X : Word I → I → ℤ} {u v w a b : Word I}

private theorem twice (x : Word I) : x + x = 0 := by
  funext i
  exact (show ∀ z : ZMod 2, z + z = 0 by decide) (x i)

private theorem mask_add (x y : I → ℤ) : mask (x+y) = mask x + mask y := by
  funext i
  simp [mask]

private theorem mask_sub (x y : I → ℤ) : mask (x-y) = mask x + mask y := by
  have eq : mask (x-y) + mask y = mask x := by rw [← mask_add,sub_add_cancel]
  rw [← eq,add_assoc,twice,add_zero]

theorem support {x : I → ℤ} (h : Ternary x) (i : I) :
    mask x i = 0 ↔ x i = 0 := by
  unfold mask
  rcases h i with hi | hi | hi <;> rw [hi] <;> decide

private theorem point {x y z : ℤ} (a : x = 0 ∨ x = 1 ∨ x = -1)
    (b : y = 0 ∨ y = 1 ∨ y = -1) (c : z = 0 ∨ z = 1 ∨ z = -1)
    (even : (x : ZMod 2) + y + z = 0) :
    let t := (x+y+z)/2
    (t = 0 ∨ t = 1 ∨ t = -1) ∧ 2*t = x+y+z := by
  revert even
  rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;>
    rcases c with rfl | rfl | rfl <;> decide

theorem half (h : Lifts V C X) (hu : u ∈ C) (hv : v ∈ C) :
    Ternary (edge X u v) ∧ 2 • edge X u v = X u + X v + X (u+v) := by
  have sum : mask (X u) + mask (X v) + mask (X (u+v)) = 0 := by
    rw [h.reads _ hu,h.reads _ hv,h.reads _ (C.add_mem hu hv),twice]
  have each (i) := point (h.tern _ hu i) (h.tern _ hv i)
    (h.tern _ (C.add_mem hu hv) i) (congrFun sum i)
  refine ⟨fun i => (each i).1,?_⟩
  funext i
  rw [Pi.smul_apply,nsmul_eq_mul]
  exact (each i).2

/-- The identity holds as an integer equality before reducing modulo two. -/
theorem telescope (h : Lifts V C X) (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C) :
    edge X u v + edge X u w + edge X v w =
      X u + X v + X w + edge X (u+v) (u+w) := by
  have diff : u+v+(u+w) = v+w := by rw [add_add_add_comm,twice,zero_add]
  have plane := (half h (C.add_mem hu hv) (C.add_mem hu hw)).2
  rw [diff] at plane
  funext i
  have h₁ := congrFun (half h hu hv).2 i
  have h₂ := congrFun (half h hu hw).2 i
  have h₃ := congrFun (half h hv hw).2 i
  have h₄ := congrFun plane i
  simp only [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,Nat.cast_ofNat] at h₁ h₂ h₃ h₄ ⊢
  omega

theorem triangle (h : Lifts V C X) (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C)
    (bad : Bad C X (u+v) (u+w)) :
    Bad C X u v ∨ Bad C X u w ∨ Bad C X v w := by
  by_contra! good
  have h₁ : mask (edge X u v) ∈ C := by_contra good.1
  have h₂ : mask (edge X u w) ∈ C := by_contra good.2.1
  have h₃ : mask (edge X v w) ∈ C := by_contra good.2.2
  have seen := C.add_mem (C.add_mem h₁ h₂) h₃
  rw [← mask_add,← mask_add,telescope h hu hv hw,mask_add,mask_add,mask_add,
    h.reads _ hu,h.reads _ hv,h.reads _ hw] at seen
  have rem := C.sub_mem seen (C.add_mem (C.add_mem hu hv) hw)
  rw [add_sub_cancel_left] at rem
  exact bad rem

private theorem swap (X : Word I → I → ℤ) (u v : Word I) : edge X u v = edge X v u := by
  funext i
  rw [edge,edge,add_comm (X u i),add_comm u v]

private theorem rotate (X : Word I → I → ℤ) (u v : Word I) :
    edge X u (u+v) = edge X u v := by
  funext i
  rw [edge,edge,← add_assoc u u v,twice,zero_add,add_right_comm]

/-- In any triangle of distinct words in a coset, two differences
from the first vertex enumerate two distinct nonzero directions. -/
theorem propagate (h : Lifts V C X) (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C)
    (bad : Bad C X a b) (ne : v ≠ w)
    (x : u+v = a ∨ u+v = b ∨ u+v = a+b)
    (y : u+w = a ∨ u+w = b ∨ u+w = a+b) :
    Bad C X u v ∨ Bad C X u w ∨ Bad C X v w := by
  have dist : u+v ≠ u+w := fun eq => ne (add_left_cancel eq)
  have eq : edge X (u+v) (u+w) = edge X a b := by
    rcases x with x | x | x <;> rcases y with y | y | y <;> rw [x,y] at dist ⊢
    · exact (dist rfl).elim
    · exact rotate X a b
    · exact swap X b a
    · exact (dist rfl).elim
    · rw [add_comm a b,rotate,swap]
    · rw [swap,rotate]
    · rw [swap,add_comm a b,rotate,swap]
    · exact (dist rfl).elim
  apply triangle h hu hv hw
  unfold Bad
  rw [eq]
  exact bad

private theorem lift_zero (h : Lifts V C X) : X 0 = 0 := by
  funext i
  exact (support (h.tern _ C.zero_mem) i).mp (congrFun (h.reads _ C.zero_mem) i)

private theorem edge_zero (h : Lifts V C X) (u : Word I) : edge X 0 u = X u := by
  funext i
  rw [edge,lift_zero h,Pi.zero_apply,zero_add,zero_add]
  omega

theorem independent (h : Lifts V C X) (hu : u ∈ C) (hv : v ∈ C) (bad : Bad C X u v) :
    u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := by
  unfold Bad at bad
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    rw [edge_zero h,h.reads _ hv] at bad
    exact bad hv
  · rintro rfl
    rw [swap,edge_zero h,h.reads _ hu] at bad
    exact bad hu
  · rintro rfl
    have same : edge X u u = X u := by
      funext i
      rw [edge,twice,lift_zero h,Pi.zero_apply,add_zero]
      omega
    rw [same,h.reads _ hu] at bad
    exact bad hu

theorem half_mem (h : Lifts V C X) (hu : u ∈ C) (hv : v ∈ C) :
    real (edge X u v) ∈ V := by
  have eq : real (edge X u v) = (2 : ℝ)⁻¹ • (real (X u) + real (X v) + real (X (u+v))) := by
    funext i
    have e := congrFun (half h hu hv).2 i
    simp only [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,Nat.cast_ofNat] at e
    simp only [real,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    rw [← Int.cast_add,← Int.cast_add,← e,Int.cast_mul,Int.cast_ofNat]
    ring
  rw [eq]
  exact V.smul_mem _ (V.add_mem (V.add_mem (h.mem _ hu) (h.mem _ hv)) (h.mem _ (C.add_mem hu hv)))

/-- Subtracting an entire lift negates its sign in the numerator. -/
def signed (X : Word I → I → ℤ) (u v : Word I) (d : Bool × Bool) :=
  edge X u v - (if d.1 then X u else 0) - (if d.2 then X v else 0)

def corner (u v : Word I) (d : Bool × Bool) : Word I :=
  (if d.1 then u else 0) + (if d.2 then v else 0)

theorem signed_half (h : Lifts V C X) (hu : u ∈ C) (hv : v ∈ C) (d : Bool × Bool) :
    2 • signed X u v d =
      (if d.1 then -X u else X u) + (if d.2 then -X v else X v) + X (u+v) := by
  funext i
  have e := congrFun (half h hu hv).2 i
  rcases d with ⟨_|_,_|_⟩ <;>
    simp [signed,Pi.smul_apply] at e ⊢ <;> omega

theorem signed_ternary (h : Lifts V C X) (hu : u ∈ C) (hv : v ∈ C) (d : Bool × Bool) :
    Ternary (signed X u v d) := by
  intro i
  have e := congrFun (signed_half h hu hv d) i
  have x := h.tern _ hu i
  have y := h.tern _ hv i
  have z := h.tern _ (C.add_mem hu hv) i
  rcases d with ⟨_|_,_|_⟩ <;> simp [Pi.smul_apply] at e <;> omega

private theorem real_sub (x y : I → ℤ) : real (x-y) = real x - real y := by
  funext i
  simp [real]

theorem signed_mem (h : Lifts V C X) (hu : u ∈ C) (hv : v ∈ C) (d : Bool × Bool) :
    real (signed X u v d) ∈ V := by
  rw [signed,real_sub,real_sub]
  apply V.sub_mem
  · apply V.sub_mem (half_mem h hu hv)
    split
    · exact h.mem _ hu
    · rw [show real (0 : I → ℤ) = 0 by funext i; simp [real]]; exact V.zero_mem
  · split
    · exact h.mem _ hv
    · rw [show real (0 : I → ℤ) = 0 by funext i; simp [real]]; exact V.zero_mem

theorem signed_mask (h : Lifts V C X) (hu : u ∈ C) (hv : v ∈ C) (d : Bool × Bool) :
    mask (signed X u v d) = mask (edge X u v) + corner u v d := by
  have zero : mask (0 : I → ℤ) = 0 := by funext i; simp [mask]
  rw [signed,mask_sub,mask_sub,add_assoc,corner]
  split <;> split <;> simp only [zero,h.reads _ hu,h.reads _ hv]

/-- The four corners are distinct, even without assuming in advance
that the two endpoints are independent. -/
theorem distinct (h : Lifts V C X) (hu : u ∈ C) (hv : v ∈ C) (bad : Bad C X u v) :
    Function.Injective (corner u v) := by
  obtain ⟨nz,mz,ne⟩ := independent h hu hv bad
  have sum : u+v ≠ 0 := fun e => ne (add_right_cancel (e.trans (twice v).symm))
  have x : u+v ≠ u := fun e => mz (add_left_cancel (e.trans (add_zero u).symm))
  have y : u+v ≠ v := fun e => nz (add_right_cancel (e.trans (zero_add v).symm))
  rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;>
    simp [corner,nz,mz,ne,sum,x,y,nz.symm,mz.symm,ne.symm,sum.symm,x.symm,y.symm]

def Rectangle (V : Submodule ℝ (I → ℝ)) (C : AddSubgroup (Word I)) (u v : Word I) :=
  ∃ m : Word I, Function.Injective (fun d => m + corner u v d) ∧
    ∀ d, Extra V C (m + corner u v d)

theorem rectangle (h : Lifts V C X) (hu : u ∈ C) (hv : v ∈ C) (bad : Bad C X u v) :
    Rectangle V C u v := by
  refine ⟨mask (edge X u v),fun _ _ eq => distinct h hu hv bad (add_left_cancel eq),
    fun d => ⟨?_,signed X u v d,signed_ternary h hu hv d,signed_mem h hu hv d,
      signed_mask h hu hv d⟩⟩
  intro inside
  have c : corner u v d ∈ C := by
    unfold corner
    apply C.add_mem <;> split <;> first | assumption | exact C.zero_mem
  have e := C.sub_mem inside c
  rw [add_sub_cancel_right] at e
  exact bad e

/-- In every translate, every triangle contains an edge whose two
endpoints generate four extra supports by changing signs. -/
theorem coset_triangle (h : Lifts V C X) (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C)
    (bad : Bad C X a b) (ne : v ≠ w)
    (x : u+v = a ∨ u+v = b ∨ u+v = a+b)
    (y : u+w = a ∨ u+w = b ∨ u+w = a+b) :
    (Bad C X u v ∧ Rectangle V C u v) ∨ (Bad C X u w ∧ Rectangle V C u w) ∨
    (Bad C X v w ∧ Rectangle V C v w) := by
  rcases propagate h hu hv hw bad ne x y with e | e | e
  · exact Or.inl ⟨e,rectangle h hu hv e⟩
  · exact Or.inr (Or.inl ⟨e,rectangle h hu hw e⟩)
  · exact Or.inr (Or.inr ⟨e,rectangle h hv hw e⟩)

assert_kernel_only TetraStereo.Combinatorics.ContactDefect.support
assert_kernel_only TetraStereo.Combinatorics.ContactDefect.half
assert_kernel_only TetraStereo.Combinatorics.ContactDefect.telescope
assert_kernel_only TetraStereo.Combinatorics.ContactDefect.triangle
assert_kernel_only TetraStereo.Combinatorics.ContactDefect.propagate
assert_kernel_only TetraStereo.Combinatorics.ContactDefect.independent
assert_kernel_only TetraStereo.Combinatorics.ContactDefect.half_mem
assert_kernel_only TetraStereo.Combinatorics.ContactDefect.signed_half
assert_kernel_only TetraStereo.Combinatorics.ContactDefect.signed_ternary
assert_kernel_only TetraStereo.Combinatorics.ContactDefect.signed_mem
assert_kernel_only TetraStereo.Combinatorics.ContactDefect.signed_mask
assert_kernel_only TetraStereo.Combinatorics.ContactDefect.distinct
assert_kernel_only TetraStereo.Combinatorics.ContactDefect.rectangle
assert_kernel_only TetraStereo.Combinatorics.ContactDefect.coset_triangle

end TetraStereo.Combinatorics.ContactDefect
