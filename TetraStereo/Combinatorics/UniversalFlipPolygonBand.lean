import TetraStereo.Combinatorics.UniversalFlipEdgeDomain
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Existence from separate length intervals, before supplying endpoints

This test reads ordinary lengths. At most one upper bound can be
longer than the sum of the others. Truncate that entry if necessary.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone
open HexagonCage.Runtime Finset

variable {J : Type} [Fintype J]

theorem band_select (l h : J → ℝ) (pos : ∀ i, 0 < l i) (ord : ∀ i, l i ≤ h i) :
    (∃ r : J → ℝ, (∀ i, r i ∈ Set.Icc (l i) (h i)) ∧ ∀ i, 2*r i ≤ ∑ j, r j) ↔
    ∀ i, l i + h i ≤ ∑ j, h j := by
  classical
  constructor
  · rintro ⟨r,b,c⟩ i
    have e : ∑ j ∈ univ.erase i, r j ≤ ∑ j ∈ univ.erase i, h j :=
      sum_le_sum fun j _ => (b j).2
    have a := c i
    rw [← add_sum_erase _ r (mem_univ i)] at a
    rw [← add_sum_erase _ h (mem_univ i)]
    linarith only [e,a,(b i).1]
  intro ok
  by_cases all : ∀ i, 2*h i ≤ ∑ j, h j
  · exact ⟨h,fun i => ⟨ord i,le_rfl⟩,all⟩
  push Not at all
  obtain ⟨k,long⟩ := all
  let u := ∑ j ∈ univ.erase k, h j
  have total : ∑ j, h j = h k + u := (add_sum_erase _ h (mem_univ k)).symm
  let r := Function.update h k u
  have rk : r k = u := Function.update_self _ _ _
  refine ⟨r,?_,?_⟩
  · intro i
    by_cases e : i = k
    · subst i
      rw [rk,Set.mem_Icc]
      constructor <;> linarith only [total,ok k,long]
    rw [show r i = h i from Function.update_of_ne e _ _]
    exact ⟨ord i,le_rfl⟩
  have sum : ∑ j, r j = u + u := by
    rw [← add_sum_erase _ r (mem_univ k),rk]
    exact congrArg (u + ·) (sum_congr rfl fun i hi =>
      Function.update_of_ne (mem_erase.mp hi).1 _ _)
  intro i
  rw [sum,two_mul]
  by_cases e : i = k
  · rw [e,rk]
  have le : h i ≤ u := single_le_sum (f := h)
    (fun j _ => (pos j).le.trans (ord j)) (mem_erase.mpr ⟨e,mem_univ i⟩)
  rw [show r i = h i from Function.update_of_ne e _ _]
  exact add_le_add le le

def totalM (h : J → ℚ) : List J → Meter ℚ
  | [] => unitOp 0
  | j::js => (totalM h js).localOp (h j + ·)

/-- One traversal control step per cell in addition to its addition. -/
def sumM (h : J → ℚ) (xs : List J) : Meter ℚ :=
  ⟨(totalM h xs).out,(totalM h xs).steps + xs.length⟩

def selectM (xs : List J) (l h : J → ℚ) : Meter (Option Bool) :=
  (sumM h xs).next fun t =>
  let valid := forAll xs fun i => (unitOp (decide (0 < l i))).and (unitOp (decide (l i ≤ h i)))
  let test := forAll xs fun i => (unitOp (l i+h i)).localOp fun z => decide (z ≤ t)
  valid.both test fun ok ans => if ok then some ans else none

omit [Fintype J] in
theorem sumM_spec (h : J → ℚ) (xs : List J) :
    (sumM h xs).out = (xs.map h).sum ∧ (sumM h xs).steps = 2*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    simp only [sumM,totalM,Meter.localOp,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    rw [ih.1]
    exact ⟨rfl,by omega⟩

omit [Fintype J] in
theorem selectM_steps (xs : List J) (l h : J → ℚ) :
    (selectM xs l h).steps = 9*xs.length + 5 := by
  simp only [selectM,Meter.next,Meter.both,(sumM_spec h xs).2,forAll,Meter.and,
    Meter.localOp,unitOp,cells_const,loop]
  omega

assert_kernel_only band_select
assert_kernel_only sumM_spec
assert_kernel_only selectM_steps
end TetraStereo.Combinatorics.Universal.Flip.Cone
