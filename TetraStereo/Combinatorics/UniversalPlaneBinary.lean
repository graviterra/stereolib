import TetraStereo.Combinatorics.UniversalPlaneBinaryBase
import TetraStereo.Combinatorics.UniversalPlaneContract
import TetraStereo.Combinatorics.UniversalContactParity

/-!
# Rational decision outside the not-all-equal regime

The first and third literals must agree unless adjacent patterns are
permitted. The first and second test independently for uniform and
alternating patterns. Whenever the first test is free outside the
not-all-equal regime, the second is free as well. A negated literal
swaps the two permissions on its incident edge.

Each clause uses one fixed-size rational template emitting two edges.
The eager RAM charges indexing, both edge cells and every parity scan,
including scans for completely permissive or inconsistent edges.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
open NAE HexagonCage.Runtime Universal.Flip.Fan

variable {n m : ℕ}

def cutQ (l h : ℚ) : ℚ := 2 + max (1 - (h-l)) 0 ^ 2 / 2

theorem cutQ_cast (l h : ℚ) : (cutQ l h : ℝ) = Hub.adjacentCut l h := by
  simp [cutQ, Hub.adjacentCut]

def hardQ (l h : ℚ) : Bool := decide (h-l < 1 ∧ cutQ l h ≤ h)

theorem hardQ_iff (l h : ℚ) : hardQ l h = true ↔ Hard l h := by
  rw [hardQ, decide_eq_true_eq, Hard, ← cutQ_cast]
  norm_cast

private def signed (x y : Literal n) (same diff : Bool) : Edge (Fin n) :=
  ⟨x.1, y.1, if x.2 = y.2 then same else diff, if x.2 = y.2 then diff else same⟩

private theorem signed_iff (s : Fin n → Bool) (x y : Literal n) (same diff : Bool) :
    (signed x y same diff).Allows s ↔
      (if eval s x = eval s y then same else diff) = true := by
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, b⟩
  simp only [signed, Edge.Allows, eval]
  cases a <;> cases b <;> cases s i <;> cases s j <;> rfl

def twoEdges (l h : ℚ) (c : Clause n) : List (Edge (Fin n)) :=
  [signed c.1 c.2.2 true (decide (cutQ l h ≤ h)),
   signed c.1 c.2.1 (decide (1 ≤ h-l ∧ 1 < h)) (decide (25/16 ≤ h))]

theorem twoEdges_iff (l h : ℚ) (easy : ¬ Hard l h) (c : Clause n) (s : Fin n → Bool) :
    (∀ e ∈ twoEdges l h c, e.Allows s) ↔
      Hub.Permits l h (eval s c.1) (eval s c.2.1) (eval s c.2.2) := by
  simp only [twoEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, signed_iff, binary_permits easy, ← cutQ_cast]
  rw [show (25:ℝ)/16 = ((25/16:ℚ):ℝ) by norm_num]
  split <;> split <;> simp only [decide_eq_true_eq] <;> norm_cast

variable (C : Fin m → Clause n) (l h : ℚ)

/-- Emit one index per step and charge the terminating empty test. -/
private def indicesM (k : ℕ) : Meter (List (Fin k)) := ⟨List.finRange k, k+1⟩

def binaryEdgesM : Meter (List (Edge (Fin n))) :=
  (indicesM m).next fun js => concatMap js fun j => unitOp (twoEdges l h (C j))

theorem binaryEdgesM_length : (binaryEdgesM C l h).out.length = 2*m := by
  have len (xs : List (Fin m)) :
      (xs.flatMap fun i => twoEdges l h (C i)).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp [twoEdges, Nat.mul_succ, add_comm]
  simp only [binaryEdgesM, indicesM, Meter.next, concatMap, unitOp, len, List.length_finRange]

theorem binaryEdgesM_steps : (binaryEdgesM C l h).steps = 5*m + 3 := by
  have len (c : Clause n) : (twoEdges l h c).length = 2 := rfl
  simp only [binaryEdgesM, indicesM, Meter.next, concatMap, unitOp, len, cells_const, loop,
    List.length_finRange]
  omega

def binaryM : Meter Bool :=
  (indicesM n).next fun xs =>
  (binaryEdgesM C l h).next fun es =>
    parityM xs es Edge.i Edge.j fun e eq => if eq then e.same else e.diff

theorem binaryM_iff (easy : ¬ Hard l h) :
    (binaryM C l h).out = true ↔ Allowed C l h := by
  simp only [binaryM, Meter.next, indicesM, parityM_iff _ _ _ _ _ List.mem_finRange]
  change (∃ s, ∀ e ∈ (binaryEdgesM C l h).out, e.Allows s) ↔ Allowed C l h
  simp only [binaryEdgesM, indicesM, Meter.next, concatMap, unitOp, List.forall_mem_flatMap,
    List.mem_finRange, forall_const, twoEdges_iff l h easy, Allowed]

def binaryCost (n m : ℕ) := 3*n + 5*m + 9 + 2*m*(10*n + 28)

theorem binaryM_steps : (binaryM C l h).steps = binaryCost n m := by
  simp only [binaryM, Meter.next, indicesM, parityM_steps, binaryEdgesM_steps,
    binaryEdgesM_length, List.length_finRange, binaryCost]
  omega

assert_kernel_only hardQ_iff
assert_kernel_only twoEdges_iff
assert_kernel_only binaryEdgesM_length
assert_kernel_only binaryEdgesM_steps
assert_kernel_only binaryM_iff
assert_kernel_only binaryM_steps

end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
