import TetraStereo.Combinatorics.UniversalEnergyFrames
import TetraStereo.Combinatorics.UniversalEnergyPacking

/-!
# Existential tests for a finite packing and for a walk of centres

Only placements in the original closed sublevel are stored. Equality
at the threshold permits a packing and forbids a step.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open Work
variable {α : Type} (D : Formula α) (p : Potential α) (a : ℚ)
  (xs : List α) (ε : ℚ) (x y : α → ℚ)

def apart (n : ℕ) : Formula (Row p n) :=
  .all (List.finRange n) fun i =>
    .all ((List.finRange n).filter fun j => decide (i ≠ j)) fun j =>
      (closeF p xs ε i j).not

def walk (n : ℕ) : Formula (Row p (n+1)) :=
  .and (matchF p xs 0 x) (.and (matchF p xs (Fin.last n) y)
    (.all (List.finRange n) fun i => closeF p xs ε i.castSucc i.succ))

variable [DecidableEq α]

def pack (n : ℕ) := decideSat (rowNames p xs n) ((frames D p a n).and (apart p xs ε n))

def reach (n : ℕ) := decideSat (rowNames p xs (n+1))
  ((frames D p a (n+1)).and (walk p xs ε x y n))

variable [Fintype α] (full : ∀ i, i ∈ xs) (he : 0 < ε)
include full he

theorem pack_iff (n : ℕ) : pack D p a xs ε n = true ↔ Packing (below D p a) ε n := by
  rw [pack,decideSat_iff _ _ (rowNames_full p xs full n)]
  refine frames_sat_iff D p a _ (fun z => ∀ i j, i ≠ j → 2*(ε : ℝ) ≤ dist (z i) (z j)) ?_
  intro ρ
  simp [apart,close_iff p xs full he]

theorem reach_iff (n : ℕ) :
    reach D p a xs ε x y n = true ↔
      ∃ z, Centres (below D p a) ε (realPoint x) (realPoint y) n z := by
  let P := fun z : Fin (n+1) → α → ℝ => z 0 = realPoint x ∧ z (Fin.last n) = realPoint y ∧
    ∀ i : Fin n, dist (z i.castSucc) (z i.succ) < 2 * (ε : ℝ)
  have h (ρ : Row p (n+1) → ℝ) : (walk p xs ε x y n).Holds ρ ↔ P (row p ρ) := by
    simp [walk,match_iff p xs full,close_iff p xs full he,P]
  rw [reach,decideSat_iff _ _ (rowNames_full p xs full _),frames_sat_iff D p a _ P h]
  exact exists_congr fun _ =>
    ⟨fun ⟨hk,hx,hy,hs⟩ => ⟨hx,hy,hk,hs⟩,fun ⟨hx,hy,hk,hs⟩ => ⟨hk,hx,hy,hs⟩⟩

assert_kernel_only pack_iff
assert_kernel_only reach_iff
end TetraStereo.Combinatorics.Universal.Energy
