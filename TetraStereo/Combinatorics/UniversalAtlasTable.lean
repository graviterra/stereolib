import TetraStereo.Combinatorics.UniversalAtlasReaderCost
import TetraStereo.Combinatorics.UniversalAtlasPacket
import TetraStereo.Combinatorics.UniversalContactSafeInput

/-!
# Materializing the reconstructed table

The runtime generates the finite label list and charges for both
nested vector traversals. Every entry is read in a bounded number
of rational operations after three stages of pivot preparation.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonCage.Runtime Universal.Flip.Fan
variable {n : ℕ}

abbrev Table (n : ℕ) := Vector (Vector ℚ n) n

def atPair (T : Table n) (i j : Fin n) := (T.get i).get j

def matrixM (K : Reader (Fin n)) : Meter (Table n) :=
  tabulateM fun i => tabulateM (K i)

theorem matrixM_out (K : Reader (Fin n)) : atPair (matrixM K).out = plain K := by
  funext i j
  rw [atPair,matrixM,tabulateM_get,tabulateM_get,plain]

theorem matrixM_steps {K : Reader (Fin n)} {b : ℕ} (h : Reads K b) :
    (matrixM K).steps ≤ loop n (loop n b) := by
  apply cells_le (show (List.finRange n).length ≤ n from List.length_finRange.le)
  intro i _
  exact cells_le (show (List.finRange n).length ≤ n from List.length_finRange.le) (fun j _ => h i j)

def tableM (o : Fin n) (B : Fin n → Fin n → ℚ) : Meter (Table n) :=
  (tipIndicesM n).next fun xs =>
    (prepareM xs (seedM (fun i j => unitOp (B i j)) o) 3).next fun F =>
      matrixM (distancesM F)

theorem tableM_out (o : Fin n) (B : Fin n → Fin n → ℚ) :
    atPair (tableM o B).out = rebuild (List.finRange n) o B := by
  simp only [tableM,Meter.next,tipIndicesM_out,matrixM_out,reader_out]
  rfl

def tableCost (n : ℕ) := 1708*n^2 + 195*n + 14

theorem tableM_steps (o : Fin n) (B : Fin n → Fin n → ℚ) :
    (tableM o B).steps ≤ tableCost n := by
  have read : Reads (fun i j => unitOp (B i j)) 1 := fun _ _ => le_rfl
  obtain ⟨setup,h⟩ := reader_steps read (List.finRange n) o
  rw [List.length_finRange] at setup
  have steps := matrixM_steps h
  simp only [tableM,Meter.next,tipIndicesM_out,tipIndicesM_steps]
  unfold tableCost
  simp only [loop] at steps
  calc
    _ ≤ n+1+(192*n+10+(1+n*((1+n*(1707+1))+1))+1)+1 := by omega
    _ = _ := by ring

assert_kernel_only matrixM_out
assert_kernel_only matrixM_steps
assert_kernel_only tableM_out
assert_kernel_only tableM_steps
end TetraStereo.Combinatorics.UniversalStereo.Atlas
