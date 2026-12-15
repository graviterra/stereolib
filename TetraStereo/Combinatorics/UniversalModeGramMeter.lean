import TetraStereo.Combinatorics.UniversalModeGram
import TetraStereo.Combinatorics.UniversalContactSafeInput

/-! # Cubic rational Gram decision

Input entries are directly indexed. At each stage a list drives the
pivot tests and a nested vector stores the entire next Schur complement.
No deeper pivot has to recompute an earlier complement. The eager meter
uses exact rational RAM operations, including the zero-denominator test.
It does not measure bit complexity.
-/

namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonCage.Runtime Universal.Flip.Fan
open scoped InnerProductSpace

variable {n : ℕ}

private def pivotM (G : QGram (n+1)) : Meter Bool :=
  (tipIndicesM (n+1)).next fun js => forAll js fun j =>
    (unitOp (decide (G j 0 = G 0 j))).and
      ((unitOp (decide (0 < G 0 0))).or (unitOp (decide (G 0 j = 0))))

private def schurCellM (G : QGram (n+1)) (i j : Fin n) : Meter ℚ :=
  let product := (unitOp (G i.succ 0)).both (unitOp (G 0 j.succ)) (· * ·)
  let scale := (unitOp (G 0 0)).localOp fun d => if d = 0 then 0 else d⁻¹
  (unitOp (G i.succ j.succ)).both (product.both scale (· * ·)) (· - ·)

private abbrev GramTable (m : ℕ) := Vector (Vector ℚ m) m

private def entry (T : GramTable n) : QGram n := fun i j => (T.get i).get j

private def schurM (G : QGram (n+1)) : Meter (GramTable n) :=
  tabulateM fun i => tabulateM (schurCellM G i)

private theorem schurM_out (G : QGram (n+1)) : entry (schurM G).out = gramTail G := by
  funext i j
  rw [entry,schurM,tabulateM_get,tabulateM_get]
  by_cases h : G 0 0 = 0 <;>
    simp [schurCellM,unitOp,Meter.both,Meter.localOp,h,gramTail,div_eq_mul_inv]

def psdM : {m : ℕ} → QGram m → Meter Bool
  | 0,_ => unitOp true
  | _+1,G => (pivotM G).and ((schurM G).next fun T => psdM (entry T))

theorem psdM_out (G : QGram n) : (psdM G).out = gramValid G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [psdM,gramValid]
    simp only [Meter.and,Meter.both,Meter.next,schurM_out,ih,pivotM,tipIndicesM_out]
    rfl

theorem psdM_iff (G : QGram n) :
    (psdM G).out = true ↔ ∃ x : Fin n → EuclideanSpace ℝ (Fin n),
      ∀ i j, ⟪x i,x j⟫_ℝ = (G i j : ℝ) := by
  rw [psdM_out,gramValid_iff]

theorem psdM_of_inner (G : QGram n) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : Fin n → E) (hx : ∀ i j, ⟪x i,x j⟫_ℝ = (G i j : ℝ)) :
    (psdM G).out = true := by
  rw [psdM_out]
  exact gramValid_of_inner G x hx

def psdCost (m : ℕ) := 3*m^3 + 10*m + 1

theorem psdM_steps_eq (G : QGram n) : (psdM G).steps = psdCost n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [psdM]
    simp only [Meter.and,Meter.both,Meter.next,ih,pivotM,tipIndicesM_steps,tipIndicesM_out,
      forAll,Meter.or,unitOp,schurM,tabulateM,schurCellM,Meter.localOp,cells_const,
      List.length_finRange,loop,psdCost]
    ring

theorem psdM_steps (G : QGram n) : (psdM G).steps ≤ psdCost n :=
  (psdM_steps_eq G).le

assert_kernel_only psdM_out
assert_kernel_only psdM_iff
assert_kernel_only psdM_of_inner
assert_kernel_only psdM_steps_eq
assert_kernel_only psdM_steps

-- A zero row before a nontrivial rank-one block and an exact zero Schur pivot.
#guard (psdM ![![0,0,0],![0,2,1],![0,1,1/2]]).out
-- Off-diagonal entry at a zero pivot, asymmetry, and an indefinite Schur complement.
#guard !(psdM ![![0,1],![1,1]]).out
#guard !(psdM ![![1,0],![1,1]]).out
#guard !(psdM ![![2,1],![1,1/3]]).out

end TetraStereo.Combinatorics.Universal.Mode
