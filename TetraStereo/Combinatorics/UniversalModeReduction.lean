import TetraStereo.Combinatorics.UniversalModeOrbit
import TetraStereo.Combinatorics.UniversalModeProjection

/-!
# Dimension reduction with exact observables and no new local dependencies

For any finite commuting family of symmetric observations, every
high-dimensional realization can be replaced in space. The replacement
preserves the observations and introduces no new affine equalities
on quadruples, including any intersections of nonincident segments.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip Matrix
open scoped InnerProductSpace
noncomputable section

variable {I J : Type} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [Fintype J] [DecidableEq I]

theorem bounded_reduction (L : J → Matrix I I ℝ)
    (sym : ∀ j, (L j).IsHermitian) (comm : ∀ j k, Commute (L j) (L k))
    (p : I → E) :
    ∃ (U : Matrix I I ℝ) (k : I → ℕ), (∀ i, k i ≤ 4*Fintype.card (Quad I)) ∧
      let y := realize U (fun i => ‖transform U p i‖) (fun i => curve (k i))
      (∀ j, energy (L j) y = energy (L j) p) ∧ NoNew p y := by
  obtain ⟨U,w,orth,inv,eq⟩ := simultaneous L sym comm
  let f := features U (fun i => ‖transform U p i‖)
  obtain ⟨k,h,g⟩ := bounded_projection (xdir f) (ydir f) (zdir f)
  exact ⟨U,k,h,match_all L p orth w eq (fun _ => norm_curve _),transfer p inv g⟩

omit [DecidableEq I] in
theorem reduction (L : J → Matrix I I ℝ)
    (sym : ∀ j, (L j).IsHermitian) (comm : ∀ j k, Commute (L j) (L k))
    (p : I → E) :
    ∃ y : I → V, (∀ j, energy (L j) y = energy (L j) p) ∧ NoNew p y := by
  classical
  obtain ⟨U,k,_,h⟩ := bounded_reduction L sym comm p
  exact ⟨_,h⟩

section
variable [AddCommGroup I]

omit [DecidableEq I] in
theorem flatten (p : I → E) : ∃ y : I → V, profile y = profile p ∧ NoNew p y := by
  classical
  obtain ⟨y,e,h⟩ := reduction shell shell_symmetric shell_commute p
  refine ⟨y,funext fun j => ?_,h⟩
  simp only [shell_total] at e
  exact congrArg (· / (Fintype.card I : ℝ)) (e j)

end

omit [DecidableEq I] [Fintype I] in
theorem NoNew.injective {p : I → E} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {y : I → F} (h : NoNew p y)
    (inj : Function.Injective p) : Function.Injective y := by
  intro a b e
  apply inj
  have g := h (b,a,b,b) 1 0 0 (by simp [residual,xdir,e])
  simpa [residual,xdir,sub_eq_zero] using g

def apart (p : I → E) (j : Quad I) :=
  ∀ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
    p j.1 + s • (p j.2.1 - p j.1) ≠ p j.2.2.1 + t • (p j.2.2.2 - p j.2.2.1)

omit [DecidableEq I] [Fintype I] in
theorem collision_eq (p : I → E) (j : Quad I) (s t : ℝ) :
    residual p j s (t-1) (-t) = p j.1 + s • (p j.2.1 - p j.1) -
      (p j.2.2.1 + t • (p j.2.2.2 - p j.2.2.1)) := by
  unfold residual xdir ydir zdir
  module

omit [DecidableEq I] [Fintype I] in
theorem NoNew.segments {p : I → E} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {y : I → F} (h : NoNew p y)
    {j : Quad I} (sep : apart p j) : apart y j := by
  intro s t hs ht he
  have g := h j s (t-1) (-t) (by rw [collision_eq,he,sub_self])
  rw [collision_eq] at g
  exact sep s t hs ht (sub_eq_zero.mp g)

def Embedded (pairs : List (Quad I)) (p : I → E) :=
  Function.Injective p ∧ ∀ j ∈ pairs, apart p j

variable [AddCommGroup I]

omit [DecidableEq I] in
theorem table_sufficient {p : I → E} {d : I → ℝ} (h : Table d p)
    {pairs : List (Quad I)} (ok : Embedded pairs p) :
    ∃ y : I → V, profile y = d ∧ Embedded pairs y := by
  obtain ⟨y,e,g⟩ := flatten p
  exact ⟨y,e.trans (profile_of_table h),g.injective ok.1,fun j hj => g.segments (ok.2 j hj)⟩

omit [DecidableEq I] in
theorem profile_iff (d : I → ℝ) (pairs : List (Quad I)) :
    (∃ y : I → V, profile y = d ∧ Embedded pairs y) ↔
      ∃ p : I → Bundle I, Table d p ∧ Embedded pairs p := by
  constructor
  · rintro ⟨y,rfl,inj,g⟩
    exact ⟨lift y,lift_table y,(lift_safe y).injective inj,
      fun j hj => (lift_safe y).segments (g j hj)⟩
  rintro ⟨p,h,g⟩
  exact table_sufficient h g

assert_kernel_only bounded_reduction
assert_kernel_only reduction
assert_kernel_only flatten
assert_kernel_only NoNew.injective
assert_kernel_only collision_eq
assert_kernel_only NoNew.segments
assert_kernel_only table_sufficient
assert_kernel_only profile_iff
end
end TetraStereo.Combinatorics.Universal.Mode
