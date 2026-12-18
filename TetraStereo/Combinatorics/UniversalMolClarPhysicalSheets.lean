import TetraStereo.Combinatorics.UniversalMolClarPhysicalSpanning

/-! # One rooted twist per site suffices for every pair

Solutions of the twisted incidence equations can be computed from
a single list indexed by sites. Exclusive-or of two rows gives a
solution for the two corresponding sites. Comparing two lists
reduces every setting test to a two-by-two binary parity.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [DecidableEq I] {E : I → I → Prop}
  {P Q R S : Drawing E} {o i j a b : Sites I}

def tip (o i : Sites I) : Bits I :=
  fun k => (decide (k = o)) ^^ (decide (k = i))

structure Sheets (P Q : Drawing E) (o : Sites I) where
  row : Sites I → Bits I
  first : ∀ i, fits P.val (row i)
  second : ∀ i, fits Q.val (moves (row i) (tip o i))

omit [DecidableEq I] in
theorem fits_moves {x y : Bits I} (p : fits P.val x) (q : fits P.val y) :
    fits P.val (moves x y) := by
  intro k
  rw [moves,moves,p,q]

theorem turn_sheet (o : Sites I) (h : i ≠ j) (x y : Bits I) :
    Bonds.flipped (turn i j (Bonds.flipped (moves x y))) =
      moves (moves x (tip o i)) (moves y (tip o j)) := by
  have aux : ∀ a b d t u : Bool, ¬(t ∧ u) →
      (if t ∨ u then !(a ^^ b) else a ^^ b) = ((a ^^ (d ^^ t)) ^^ (b ^^ (d ^^ u))) := by decide +kernel
  have p (k : Sites I) : ¬(decide (k = i) = true ∧ decide (k = j) = true) := by
    simpa using (show ¬(k = i ∧ k = j) from fun ⟨a,b⟩ => h (a.symm.trans b))
  funext k
  have e := aux (x k) (y k) (decide (k = o)) _ _ (p k)
  simp only [decide_eq_true_eq] at e
  cases k with
  | inl k => exact e
  | inr k =>
    simp only [Bonds.flipped,turn,moves,tip,Sum.elim_inr]
    simpa only [apply_ite (!·),Bool.not_not] using e

def solution (A : Sheets P Q o) (i j : Sites I) :=
  Bonds.flipped (moves (A.row i) (A.row j))

theorem solution_twist (A : Sheets P Q o) (h : i ≠ j) : Twist P Q i j (solution A i j) := by
  simp only [Twist,Star.accepts,solution,Support.flipped_twice,turn_sheet o h]
  exact ⟨fits_moves (A.first _) (A.first _),fits_moves (A.second _) (A.second _)⟩

def code (A : Sheets P Q o) (B : Sheets R S o) (i a : Sites I) :=
  A.row i a ^^ B.row i a

theorem sheet_change (A : Sheets P Q o) (B : Sheets R S o) (i j a : Sites I) :
    moves (solution A i j) (solution B i j) a = (code A B i a ^^ code A B j a) := by
  have u : ∀ p q r s : Bool, ((p ^^ q) ^^ (r ^^ s)) = ((p ^^ r) ^^ (q ^^ s)) := by decide +kernel
  have v : ∀ p q r s : Bool, ((!(p ^^ q)) ^^ (!(r ^^ s))) = ((p ^^ r) ^^ (q ^^ s)) :=
    by decide +kernel
  cases a
  · exact u _ _ _ _
  exact v _ _ _ _

variable [Fintype I]

theorem sheet_criterion (f : collision P Q R S) (g : Spanning P Q)
    (A : Sheets P Q o) (B : Sheets R S o) (h : i ≠ j) :
    variation (ray P Q R S) (ray R S P Q) (xmask i j) ≠ 0 ↔
      ∃ a b, outside i j a ∧ outside i j b ∧
        (code A B i a ^^ code A B j a) ≠ (code A B i b ^^ code A B j b) := by
  rw [spanning_setting f g h (solution_twist A h) (solution_twist B h)]
  simp only [sheet_change]

assert_kernel_only solution_twist
assert_kernel_only sheet_change
assert_kernel_only sheet_criterion
end
end TetraStereo.Clar.Physical
