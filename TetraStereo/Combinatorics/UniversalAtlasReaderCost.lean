import TetraStereo.Combinatorics.UniversalAtlasReader

/-!
# Separate costs for choosing rows and reading one result

A single stage evaluates a residual entry using four previous entries.
The depth is three in the spatial algorithm. The setup is linear in the
number of labels and the cost per output entry is bounded independently
of that number, even when none of the subexpressions are memoized.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonCage.Runtime
variable {I : Type}

def Reads (K : Reader I) (b : ℕ) := ∀ i j, (K i j).steps ≤ b

def entryCost : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,b => 3*b+3 + entryCost k (4*b+3)

def prepCost (n : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,b => loop n (b+1) + prepCost n k (4*b+3) + 2

variable {K : Reader I} {b : ℕ}

theorem Reads.rank (h : Reads K b) (a : I) : Reads (rankM K a) (3*b+2) := by
  intro i j
  simp only [rankM,Meter.both]
  have := h a i
  have := h a j
  have := h a a
  omega

theorem Reads.reduce (h : Reads K b) (a : I) : Reads (reduceM K a) (4*b+3) := by
  intro i j
  change (K i j).steps + (rankM K a i j).steps + 1 ≤ _
  have := h i j
  have := h.rank a i j
  omega

theorem Reads.seed [DecidableEq I] (h : Reads K b) (o : I) :
    Reads (seedM K o) (3*b+5) := by
  intro i j
  simp only [seedM,Meter.next,unitOp,decide_eq_true_eq]
  have := h o i
  have := h o j
  have := h i j
  split
  · omega
  simp only [Meter.localOp,Meter.both]
  omega

theorem Reads.distances (h : Reads K b) : Reads (distancesM K) (3*b+3) := by
  intro i j
  simp only [distancesM,Meter.both,Meter.localOp]
  have := h i i
  have := h j j
  have := h i j
  omega

theorem Reads.prepare (h : Reads K b) (xs : List I) (k : ℕ) :
    (prepareM xs K k).steps ≤ prepCost xs.length k b ∧
      Reads (prepareM xs K k).out (entryCost k b) := by
  induction k generalizing K b with
  | zero => exact ⟨le_rfl,fun _ _ => le_rfl⟩
  | succ k ih =>
    have scan : (first xs fun i => (K i i).localOp (fun x => decide (0 < x))).steps ≤
        loop xs.length (b+1) :=
      cells_le le_rfl (fun i _ => Nat.succ_le_succ (h i i))
    rw [prepareM,prepCost,entryCost]
    generalize (first xs fun i => (K i i).localOp (fun x => decide (0 < x))) = scanM at scan ⊢
    simp only [Meter.next]
    cases scanM.out with
    | none =>
      exact ⟨by simp only [unitOp]; omega,fun _ _ => by change 1 ≤ _; omega⟩
    | some a =>
      obtain ⟨setup,fetch⟩ := ih (h.reduce a)
      constructor
      · simp only [Meter.localOp]
        omega
      intro i j
      simp only [Meter.localOp,Meter.both]
      have := h.rank a i j
      have := fetch i j
      omega

theorem reader_steps [DecidableEq I] (h : Reads K 1) (xs : List I) (o : I) :
    (prepareM xs (seedM K o) 3).steps ≤ 192*xs.length + 10 ∧
    Reads (distancesM (prepareM xs (seedM K o) 3).out) 1707 := by
  obtain ⟨setup,fetch⟩ := (h.seed o).prepare xs 3
  constructor
  · simp only [prepCost,loop] at setup
    omega
  exact fetch.distances

assert_kernel_only Reads.prepare
assert_kernel_only reader_steps
end TetraStereo.Combinatorics.UniversalStereo.Atlas
