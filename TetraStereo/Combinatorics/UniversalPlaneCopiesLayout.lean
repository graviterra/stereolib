import TetraStereo.Combinatorics.UniversalPlaneCopies
import TetraStereo.Combinatorics.UniversalPlaneHub

/-!
# Distinct clause hubs over consecutive literal copies

Allocate three successive variable positions to each clause. Its
three fresh positive literals then have exactly the coordinates of
the three tips in the hub construction. Hub intervals are disjoint.
Their positive second coordinate excludes every literal, while the
first coordinate separates them from the three anchors.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
open HexagonStrip NAE

variable {n m : ℕ}

noncomputable def center (n : ℕ) (j : Fin m) : ℝ := n + 3*(j.val:ℝ) + 3

abbrev Sites (n m : ℕ) := Label (n+3*m) ⊕ Fin m

variable (g : Fin (n+3*m) → Bool)

noncomputable def apex (j : Fin m) : V :=
  Hub.point (center n j) (eval g (slot n j 0)) (eval g (slot n j 1)) (eval g (slot n j 2))

noncomputable def layout : Sites n m → V := Sum.elim (NAE.point (bits g)) (apex g)

private theorem literal_tip (l : Literal (n+3*m)) :
    NAE.point (bits g) (.inr l) = Hub.tip (t l) (eval g l) := by
  simp [NAE.point,X,Y,Z,bits,sign,Hub.tip]

theorem tip_left (j : Fin m) :
    NAE.point (bits g) (.inr (slot n j 0)) =
      Hub.tip (center n j - 1) (eval g (slot n j 0)) := by
  rw [literal_tip]
  congr 1
  norm_num [t,slot,center]
  ring

theorem tip_middle (j : Fin m) :
    NAE.point (bits g) (.inr (slot n j 1)) =
      Hub.tip (center n j) (eval g (slot n j 1)) := by
  rw [literal_tip]
  congr 1
  norm_num [t,slot,center]
  ring

theorem tip_right (j : Fin m) :
    NAE.point (bits g) (.inr (slot n j 2)) =
      Hub.tip (center n j + 1) (eval g (slot n j 2)) := by
  rw [literal_tip]
  congr 1
  norm_num [t,slot,center]
  ring

/-- At a sharp endpoint the second coordinate can vanish. A third
coordinate strictly between the two literal levels still excludes collisions. -/
theorem layout_clear {g : Fin (n+3*m) → Bool} {q : Fin m → V}
    (near : ∀ j, center n j - 1 ≤ q j 0 ∧ q j 0 ≤ center n j + 1)
    (off : ∀ j, q j 1 ≠ 0 ∨ |q j 2| < 1) :
    Function.Injective (Sum.elim (NAE.point (bits g)) q) := by
  have order : StrictMono (fun j => q j 0) := by
    intro i j lt
    have gap : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from lt)
    have sep : center n i + 1 < center n j - 1 := by unfold center; linarith
    exact (near i).2.trans_lt (sep.trans_le (near j).1)
  have separate (i : Label (n+3*m)) (j : Fin m) :
      NAE.point (bits g) i ≠ q j := by
    intro eq
    cases i with
    | inl k =>
      have small : (X (.inl k : Label (n+3*m)):ℝ) ≤ 1 := by
        by_cases h : k = 1 <;> simp [X,h]
      have big : 1 < center n j - 1 := by
        unfold center
        linarith only [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) j.val]
      have x : (X (.inl k : Label (n+3*m)):ℝ) = q j 0 := congrArg (fun v : V => v 0) eq
      exact (small.trans_lt (big.trans_le (near j).1)).ne x
    | inr l =>
      have o := off j
      rw [← eq] at o
      change ((0:ℚ):ℝ) ≠ 0 ∨ |NAE.sign (bits g (.inr l))| < 1 at o
      cases e : bits g (.inr l) <;> norm_num [NAE.sign,e] at o
  rintro (i | i) (j | j) eq
  · exact congrArg Sum.inl (NAE.distinct g eq)
  · exact (separate i j eq).elim
  · exact (separate j i eq.symm).elim
  exact congrArg Sum.inr (order.injective (congrArg (fun v : V => v 0) eq))

theorem layout_separated {g : Fin (n+3*m) → Bool} {q : Fin m → V}
    (near : ∀ j, center n j - 1 ≤ q j 0 ∧ q j 0 ≤ center n j + 1)
    (off : ∀ j, q j 1 ≠ 0) :
    Function.Injective (Sum.elim (NAE.point (bits g)) q) :=
  layout_clear near (fun j => .inl (off j))

theorem layout_injective : Function.Injective (layout (n:=n) (m:=m) g) :=
  layout_separated (g := g) (q := apex g)
    (fun _ => Hub.near _ _ _ _) (fun _ => (Hub.above _ _ _ _).ne')

assert_kernel_only tip_left
assert_kernel_only tip_middle
assert_kernel_only tip_right
assert_kernel_only layout_clear
assert_kernel_only layout_separated
assert_kernel_only layout_injective
end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
