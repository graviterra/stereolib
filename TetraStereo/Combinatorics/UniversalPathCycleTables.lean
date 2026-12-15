import Mathlib.SetTheory.Cardinal.Finite
import TetraStereo.Combinatorics.UniversalPathCycle
import TetraStereo.Combinatorics.UniversalPathCycleBounds

/-!
# Exactly two distance tables realize the local octagon data

The missing pairs are the four diameters. For three of them, two
triangles force opposite inequalities on every competing distance.
The fourth pair has two candidates and both occur. The competitor
does not have to satisfy any additional nondegeneracy assumptions.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Cycle
open HexagonStrip HexagonCage Atlas.Height
noncomputable section

abbrev Short (i j : Label) := i.val ≤ j.val + 3 ∧ j.val ≤ i.val + 3 ∨
    i.val + 5 ≤ j.val ∨ j.val + 5 ≤ i.val

def Reads (q : Label → V) := ∀ i j, Short i j → table (point false) i j = table q i j

theorem reads (flip : Bool) : Reads (point flip) := by
  cases flip
  · exact fun _ _ _ => rfl
  exact through_three

variable {q : Label → V}

private theorem local_five (h : Reads q) (a b c x y : Label)
    (short : ∀ i ∈ [a,b,c], ∀ j ∈ [a,b,c,x,y], Short i j) :
    Five (point false) q a b c x y :=
  fun i hi j hj => h _ _ (short i hi j hj)

private theorem ha : 0 < 2*h := by linarith only [h_pos]
private theorem hb : 0 < 2*h*s := mul_pos ha (by linarith only [s_bounds.1])
private theorem hc : 0 < 2*h*(s+2) := mul_pos ha (by linarith only [s_bounds.1])

theorem fixed15 (r : Reads q) : table (point false) 1 5 = table q 1 5 := by
  apply triangles_pin (local_five r 0 2 3 1 5 (by decide +kernel))
    (local_five r 0 2 7 1 5 (by decide +kernel))
  · convert mul_pos hb ha using 1
    norm_num [vol,volumeAt,det,point,Matrix.cons_val_two,b]
    ring
  convert neg_neg_of_pos (mul_pos ha hc) using 1
  norm_num [vol,volumeAt,det,point,Matrix.cons_val_two,b]
  ring

theorem fixed26 (r : Reads q) : table (point false) 2 6 = table q 2 6 := by
  apply triangles_pin (local_five r 0 1 7 2 6 (by decide +kernel))
    (local_five r 0 1 3 2 6 (by decide +kernel))
  · convert mul_pos ha ha using 1
    norm_num [vol,volumeAt,det,point,Matrix.cons_val_two,b]
    ring
  convert neg_neg_of_pos (mul_pos hb hc) using 1
  norm_num [vol,volumeAt,det,point,Matrix.cons_val_two,b]
  ring

theorem fixed37 (r : Reads q) : table (point false) 3 7 = table q 3 7 := by
  apply triangles_pin (local_five r 0 1 2 3 7 (by decide +kernel))
    (local_five r 0 1 6 3 7 (by decide +kernel))
  · convert mul_pos hb ha using 1
    norm_num [vol,volumeAt,det,point,Matrix.cons_val_two,b]
    ring
  convert neg_neg_of_pos (mul_pos hc ha) using 1
  norm_num [vol,volumeAt,det,point,Matrix.cons_val_two,b]
  ring

theorem choices04 (r : Reads q) :
    table (point false) 0 4 = table q 0 4 ∨ table (point true) 0 4 = table q 0 4 := by
  apply exhaustive_pair (local_five r 1 2 3 0 4 (by decide +kernel))
    (local_five (reads true) 1 2 3 0 4 (by decide +kernel)) _ changed.ne
  have eq : vol (point false) 1 2 3 0 = 2*h*s := by
    norm_num [vol,volumeAt,det,point,Matrix.cons_val_two,b]
    ring
  rw [eq]
  exact hb.ne'

private theorem reversed {i j : Label} (e : table (point false) i j = table q i j) :
    table (point false) j i = table q j i := by
  unfold table
  rw [norm_sub_rev,norm_sub_rev (q j)]
  exact e

def Axial (i j : Label) := i = 0 ∧ j = 4 ∨ i = 4 ∧ j = 0

theorem forced (r : Reads q) (i j : Label) (safe : ¬Axial i j) :
    table (point false) i j = table q i j := by
  have cases8 : ∀ x y : Label, ¬(x = 0 ∧ y = 4 ∨ x = 4 ∧ y = 0) →
      Short x y ∨ x = 1 ∧ y = 5 ∨ x = 2 ∧ y = 6 ∨ x = 3 ∧ y = 7 ∨
        x = 5 ∧ y = 1 ∨ x = 6 ∧ y = 2 ∨ x = 7 ∧ y = 3 := by decide +kernel
  rcases cases8 i j safe with short|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact r i j short
  · exact fixed15 r
  · exact fixed26 r
  · exact fixed37 r
  · exact reversed (fixed15 r)
  · exact reversed (fixed26 r)
  exact reversed (fixed37 r)

theorem determined {p : Label → V} (rp : Reads p) (rq : Reads q) :
    table p = table q ↔ table p 0 4 = table q 0 4 := by
  constructor
  · exact fun e => congrFun (congrFun e 0) 4
  intro eq
  funext i j
  by_cases key : Axial i j
  · rcases key with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact eq
    unfold table
    rw [norm_sub_rev,norm_sub_rev (q 4)]
    exact eq
  exact (forced rp i j key).symm.trans (forced rq i j key)

theorem full_iff :
    Reads q ↔ table (point false) = table q ∨ table (point true) = table q := by
  constructor
  · intro r
    rw [determined (reads false) r,determined (reads true) r]
    exact choices04 r
  rintro (e|e) i j near <;> rw [← e]
  exact through_three i j near

abbrev Tables := {D : Label → Label → ℝ // ∃ p, Reads p ∧ table p = D}

def measured (flip : Bool) : Tables := ⟨_,point flip,reads flip,rfl⟩

theorem table_inj : Function.Injective measured := by
  intro x y eq
  have e : D x 0 4 = D y 0 4 := congrFun (congrFun (congrArg Subtype.val eq) 0) 4
  cases x <;> cases y
  · rfl
  · exact (changed.ne e).elim
  · exact (changed.ne e.symm).elim
  rfl

def tableEquiv : Bool ≃ Tables := Equiv.ofBijective measured (by
  refine ⟨table_inj,?_⟩
  rintro ⟨_,q,r,rfl⟩
  rcases full_iff.mp r with e | e
  · exact ⟨false,Subtype.ext e⟩
  exact ⟨true,Subtype.ext e⟩)

theorem table_count : Nat.card Tables = 2 := by rw [← Nat.card_congr tableEquiv]; simp

assert_kernel_only forced
assert_kernel_only determined
assert_kernel_only full_iff
assert_kernel_only tableEquiv
assert_kernel_only table_count
assert_kernel_only fixed15
assert_kernel_only fixed26
assert_kernel_only fixed37
assert_kernel_only choices04
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Cycle
