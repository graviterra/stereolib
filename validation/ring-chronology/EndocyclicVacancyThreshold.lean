import HeterocycleVacancyWeights

namespace EndocyclicVacancyThreshold
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingMancudePositions RingAlkeneSphereAudit
open RingRationalLigand (Table)
open private later from TetraStereo.Engine.RingAlkeneSphereAudit
open private armWith? vacancySystems VacancyConvention VacancyConvention.mancude1966 from TetraStereo.Engine.RingMancudePositions

def rows (m : RawMolecule) (history : List Nat) (a : Nat) : Option Table :=
  let es := m.localizedMancudeEdges
  armWith? m es (vacancySystems m es VacancyConvention.mancude1966) history a

def returnRow (paths : List Nat × List Nat × List Nat) (last : ℚ) : List (List Nat × ℚ) :=
  [(paths.1,6),(paths.2.1,6),(paths.2.2,last)]

/-- A first unequal sphere after any number of tied addressed spheres.
The frontier trees may diverge arbitrarily after that sphere. -/
theorem after_ties {left right : Table}
    (ties : List.Forall₂ (fun a b => compareSparseCanonicalLayer compareRule1aValue a b = .eq) left right)
    (x y : Table) {winner : Bool} (h : scan x y = .first 0 winner) :
    scan (left ++ x) (right ++ y) = .first left.length winner := by
  induction ties with
  | nil => exact h
  | cons eq _ ih => simp [scan,eq,ih,later]

/-- At a fresh opposite-carbon return the two copies of the starting carbon
are followed by B. The competing terminal ring presents two carbons and
its fractional duplicate at the same addresses. -/
theorem return_threshold (k : Nat) (paths : List Nat × List Nat × List Nat)
    (afterReturn afterRing : Table) :
    let n := 2*k+1
    scan (returnRow paths 5 :: afterReturn) (returnRow paths (canonicalLabelValue (oddLabel n)) :: afterRing) =
      .first 0 (decide (n < 6)) := by
  dsimp only [returnRow]
  have arithmetic : canonicalLabelValue (oddLabel (2*k+1)) = (12*(k:ℚ))/(2*k+1) := by
    simp [canonicalLabelValue,oddLabel,CIPAtomicLabel.effectiveDenominator]
    ring
  have pos : (0:ℚ) < 2*(k:ℚ)+1 := by positivity
  have cc : compareRule1aValue 6 6 = .eq := by decide
  by_cases small : 2*k+1 < 6
  · have bound : (k:ℚ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
    have h : canonicalLabelValue (oddLabel (2*k+1)) < 5 := by
      rw [arithmetic,div_lt_iff₀ pos]
      linarith
    have cmp : compareRule1aValue 5 (canonicalLabelValue (oddLabel (2*k+1))) = .gt := by
      simp [compareRule1aValue,compareOfLessAndEq,not_lt_of_gt h,ne_of_gt h]
    simp [scan,compareSparseCanonicalLayer,List.compareLex_cons_cons,compareSparseCanonicalEntry_samePath,
      cc,cmp,small]
  · have bound : (3:ℚ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    have h : 5 < canonicalLabelValue (oddLabel (2*k+1)) := by
      rw [arithmetic,lt_div_iff₀ pos]
      linarith
    have cmp : compareRule1aValue 5 (canonicalLabelValue (oddLabel (2*k+1))) = .lt := by
      simp [compareRule1aValue,compareOfLessAndEq,h]
    simp [scan,compareSparseCanonicalLayer,List.compareLex_cons_cons,compareSparseCanonicalEntry_samePath,
      cc,cmp,small]

/-- The public arm comparison on any molecular graph with this frontier.
The premises preserve the actual occurrence addresses from the two arms. -/
theorem molecular_return {m : RawMolecule} {h : List Nat} {a b k : Nat} {paths}
    {left right xs ys : Table}
    (ties : List.Forall₂ (fun x y => compareSparseCanonicalLayer compareRule1aValue x y = .eq) left right)
    (ring : rows m h a = some (left ++ returnRow paths 5 :: xs))
    (pendant : rows m h b = some (right ++ returnRow paths (canonicalLabelValue (oddLabel (2*k+1))) :: ys)) :
    mancude1966Arms? m h a b = some (.first left.length (decide (2*k+1 < 6))) := by
  change (do return scan (← rows m h a) (← rows m h b)) = _
  rw [ring,pendant]
  exact congrArg some (after_ties ties _ _ (return_threshold k paths xs ys))

/-- On entry from the opposite end the ring arm can end at the shared
frontier. A continuing pendant then wins regardless of its next label. -/
theorem molecular_terminal {m : RawMolecule} {h : List Nat} {a b : Nat}
    {left right ys : Table} {nextRow}
    (ties : List.Forall₂ (fun x y => compareSparseCanonicalLayer compareRule1aValue x y = .eq) left right)
    (ring : rows m h a = some left)
    (pendant : rows m h b = some (right ++ nextRow :: ys)) :
    mancude1966Arms? m h a b = some (.first left.length false) := by
  change (do return scan (← rows m h a) (← rows m h b)) = _
  rw [ring,pendant]
  simpa using congrArg some (after_ties ties [] (nextRow :: ys) (winner := false) rfl)

end EndocyclicVacancyThreshold
assert_kernel_only EndocyclicVacancyThreshold.after_ties
assert_kernel_only EndocyclicVacancyThreshold.return_threshold
assert_kernel_only EndocyclicVacancyThreshold.molecular_return
assert_kernel_only EndocyclicVacancyThreshold.molecular_terminal
