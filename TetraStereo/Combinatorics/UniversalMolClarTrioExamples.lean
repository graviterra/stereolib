import TetraStereo.Combinatorics.UniversalMolClarTrioMinimum
import TetraStereo.Combinatorics.UniversalMolClarCounts
import TetraStereo.Combinatorics.UniversalMolClarPatch38

/-! # Optimal numbers of three-axis outcome entries for the three disks -/
namespace TetraStereo.Clar.Trio
open Finset Matching
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}

def Optimum (c : Chart E) (n : ℕ) : Prop :=
  (∃ S : Finset (Bits I), S.card = n ∧
    Four.Complete E (fun z : ↥S => observe c z.val)) ∧
  ∀ {k : ℕ} (L : Fin k → Four.Reading I), Four.Complete E L → n ≤ k

theorem optimum (c : Chart E) : Optimum c (Fintype.card (Drawing E)^2 - 1) :=
  ⟨minimum c,fun L h => by simpa using Four.lower c (L := L) h⟩

theorem count (c : Chart E) {n : ℕ} (hn : Nat.card (Drawing E) = n) :
    Optimum c (n ^ 2 - 1) := by
  rw [←hn,Nat.card_eq_fintype_card]
  exact optimum c

theorem disk28 : Optimum Patch28.chart 1155 :=
  count Patch28.chart ((@Nat.card_eq_fintype_card _ _).trans Patch28.drawings)
theorem disk38 : Optimum Patch38.chart 18495 :=
  count Patch38.chart ((@Nat.card_eq_fintype_card _ _).trans Patch38.drawings)
theorem disk50 : Optimum Patch50.chart 462399 :=
  count Patch50.chart ((@Nat.card_eq_fintype_card _ _).trans Patch50.drawings)

assert_kernel_only disk28
assert_kernel_only disk38
assert_kernel_only disk50
end
end TetraStereo.Clar.Trio
