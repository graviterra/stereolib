import OddMancudeVacancy

namespace HeterocycleVacancyWeights
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine.RingMancudePositions

/-- Number the observed atom by its distance clockwise from the vacancy.
The preceding ring edge ends there and the outgoing edge starts there. -/
def copyAt (edge : Nat → Bool) (left right d : Nat) : Nat :=
  if edge d then right else if d > 0 && edge (d-1) then left else 0

theorem forced_copy {k : Nat} {edge : Nat → Bool} (valid : OddMancudeVacancy.Placement k edge)
    (left right d : Nat) (bound : d ≤ 2*k) :
    copyAt edge left right d = if d = 0 then 0 else if d%2 = 1 then right else left := by
  have alt := (OddMancudeVacancy.placement_iff ..).mp valid
  rw [copyAt,alt d bound,alt (d-1) (by omega)]
  by_cases zero : d = 0
  · simp [zero]
  · have pos : d > 0 := by omega
    by_cases odd : d%2 = 1
    · simp [odd,zero]
    · simp [odd,zero,pos,show (d-1)%2 = 1 by omega]

private theorem numerator (k left right : Nat) :
    ((List.range (2*k+1)).map (fun d => if d = 0 then 0 else if d%2 = 1 then right else left)).sum =
      k*(left+right) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = ((2*k+1)+1)+1 by omega,
      List.range_succ (n := (2*k+1)+1),List.range_succ (n := 2*k+1)]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
      Nat.add_zero,ih]
    rw [if_neg (show 2*k+1 ≠ 0 by omega),if_pos (show (2*k+1)%2 = 1 by omega),
      if_neg (show 2*k+1+1 ≠ 0 by omega),if_neg (show (2*k+1+1)%2 ≠ 1 by omega),
      Nat.succ_mul k]
    omega

/-- For any odd cycle and arbitrary atomic numbers at the two neighbors,
the forced placement gives the exact numerator and denominator used by the reader. -/
theorem cycle_mean {k : Nat} {edge : Nat → Bool} (valid : OddMancudeVacancy.Placement k edge)
    (left right : Nat) :
    (⟨((List.range (2*k+1)).map (copyAt edge left right)).sum,2*k+1⟩ : CIPAtomicLabel) =
      oddPartnerLabel (2*k+1) (left+right) := by
  have values := List.map_congr_left (l := List.range (2*k+1))
    (fun d h => forced_copy valid left right d (by have := List.mem_range.mp h; omega))
  rw [values,numerator]
  simp [oddPartnerLabel,show (2*k+1)/2 = k by omega]

/-- An integer atom at the first discrepant entry is outranked exactly at
this cross-product threshold. All previous entries must already agree. -/
theorem above_integer (k left right z : Nat) :
    (z : ℚ) < canonicalLabelValue (oddPartnerLabel (2*k+1) (left+right)) ↔
      z*(2*k+1) < k*(left+right) := by
  simp only [canonicalLabelValue,oddPartnerLabel,CIPAtomicLabel.effectiveDenominator,
    max_eq_left (show 1 ≤ 2*k+1 by omega)]
  rw [lt_div_iff₀ (by positivity)]
  have half : (2*k+1)/2 = k := by omega
  rw [half]
  exact_mod_cast Iff.rfl

end HeterocycleVacancyWeights
assert_kernel_only HeterocycleVacancyWeights.forced_copy
assert_kernel_only HeterocycleVacancyWeights.cycle_mean
assert_kernel_only HeterocycleVacancyWeights.above_integer
