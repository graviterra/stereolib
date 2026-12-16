import TetraStereo.Combinatorics.FourRiseHierarchy

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Rise

namespace Six
def moduli (i : Fin 7) : ℕ :=
  match i.val with
  | 0 => 5
  | 1 => 7
  | 2 => 8
  | 3 => 9
  | 4 => 11
  | 5 => 13
  | _ => 17

theorem length : ∏ i, moduli i = 6126120 := by decide +kernel
def exampleChart : Chart 7 6126120 := by
  rw [← length]
  exact chart (by decide) moduli (by decide) (by decide)

def x := exampleChart.word false
def y := exampleChart.word true

theorem pair : (ones x).card = 14 ∧ (ones y).card = 14 ∧ Threshold 8 x y :=
  ⟨exampleChart.size _,exampleChart.size _,exampleChart.threshold (by decide)
    (by decide) (by decide)⟩

theorem six_fails : parityCounts 6 x = parityCounts 6 y ∧
    record 7 x = record 7 y ∧ x ∉ views y ∧ parityCounts 8 x ≠ parityCounts 8 y := by
  have t := pair.2.2
  exact ⟨(t.exactScans 6 (by decide) (by decide)).mpr (by decide),
    (t.exactOrder 7).mpr (by decide),t.distinct,
    fun h => (lt_irrefl 8) ((t.exactScans 8 (by decide) (by decide)).mp h)⟩

assert_kernel_only six_fails
end Six

end Rise

end
end TetraStereo.Four
