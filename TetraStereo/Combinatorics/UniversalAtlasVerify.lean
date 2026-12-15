import TetraStereo.Combinatorics.UniversalAtlasTable
import TetraStereo.Combinatorics.UniversalAtlasWord

/-!
# Verifying a reconstructed table against partial observations

No promise of Euclidean input is made. The decoder produces a squared-distance
table realizable in three dimensions. The final test demands injectivity,
all specified observations and all original constraints. Each call
to a fixed-size local predicate counts as one template operation.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip HexagonCage.Runtime Universal.Flip.Fan

variable {I : Type}

abbrev Observations (I : Type) := I → I → Option ℚ

def Matches (O : Observations I) (D : I → I → ℚ) :=
  ∀ i j, ∀ d, O i j = some d → D i j = d

def oneEntry [DecidableEq I] (O : Observations I) (D : I → I → ℚ) (i j : I) :=
  (decide (i = j) || decide (0 < D i j)) && (O i j).all (fun d => D i j == d)

def verifyM [DecidableEq I] (xs : List I) (O : Observations I) (D : I → I → ℚ)
    (cs : List (Constraint I)) :=
  let pairs := forAll xs fun i => forAll xs fun j => unitOp (oneEntry O D i j)
  pairs.and (wordM D cs)

theorem entries_iff [DecidableEq I] (O : Observations I) (D : I → I → ℚ) :
    (∀ i j, oneEntry O D i j = true) ↔
    (∀ i j, i ≠ j → 0 < D i j) ∧ Matches O D := by
  have atOne (i j) : oneEntry O D i j = true ↔
      (i ≠ j → 0 < D i j) ∧ ∀ d, O i j = some d → D i j = d := by
    unfold oneEntry
    cases O i j <;> simp [or_iff_not_imp_left]
  simp only [atOne,Matches,forall_and]

theorem verifyM_steps [DecidableEq I] (xs : List I) (O : Observations I)
    (D : I → I → ℚ) (cs : List (Constraint I)) :
    (verifyM xs O D cs).steps = 2*xs.length^2 + 2*xs.length + 4*cs.length + 5 := by
  simp only [verifyM,forAll,Meter.and,Meter.both,wordM_steps,cells_const,unitOp,loop]
  ring

theorem verifyM_iff [DecidableEq I] {xs : List I} (full : ∀ i, i ∈ xs)
    (O : Observations I) {D : I → I → ℚ}
    (built : ∃ p : I → V, ∀ i j, ‖p i-p j‖^2 = (D i j:ℝ)) (cs : List (Constraint I)) :
    (verifyM xs O D cs).out = true ↔ Matches O D ∧ Global (liftQ D) cs := by
  simp only [verifyM,Meter.and,Meter.both,forAll,List.all_eq_true,unitOp,
    Bool.and_eq_true,full,forall_const,entries_iff]
  constructor
  · rintro ⟨⟨pos,matchD⟩,signs⟩
    obtain ⟨p,eq⟩ := built
    have inj : Function.Injective p := by
      intro i j e
      by_contra ne
      have lt := Rat.cast_pos (K := ℝ) |>.mpr (pos i j ne)
      rw [← eq,e] at lt
      simp at lt
    refine ⟨matchD,?_⟩
    rcases (wordM_iff eq cs).mp signs with ok|ok
    · exact ⟨p,eq,inj,ok⟩
    exact ⟨-p,fun i j => (neg_distance p i j).trans (eq i j),
      fun _ _ e => inj (neg_injective e),ok⟩
  rintro ⟨matchD,p,eq,inj,ok⟩
  have dist : ∀ i j, ‖p i-p j‖^2 = (D i j:ℝ) := eq
  refine ⟨⟨fun i j ne => ?_,matchD⟩,(wordM_iff dist cs).mpr (.inl ok)⟩
  exact (Rat.cast_pos (K := ℝ)).mp ((dist i j) ▸
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne ne)))))

variable {n : ℕ} (o : Fin n) (O : Observations (Fin n)) (B : Fin n → Fin n → ℚ)
  (cs : List (Constraint (Fin n)))

def inspectM :=
  (tableM o B).next fun D =>
  (tipIndicesM n).next fun xs => verifyM xs O (atPair D) cs

def inspectCost (n m : ℕ) := 1710*n^2 + 198*n + 4*m + 22

theorem inspectM_steps : (inspectM o O B cs).steps ≤ inspectCost n cs.length := by
  simp only [inspectM,Meter.next,tipIndicesM_out,tipIndicesM_steps,
    verifyM_steps,List.length_finRange,inspectCost]
  have h := tableM_steps o B
  unfold tableCost at h
  omega

theorem inspectM_iff :
    (inspectM o O B cs).out = true ↔
      let T := rebuild (List.finRange n) o B
      Matches O T ∧ Global (liftQ T) cs := by
  simp only [inspectM,Meter.next,tipIndicesM_out,tableM_out]
  apply verifyM_iff List.mem_finRange
  change ∃ p : Fin n → V, ∀ i j, ‖p i-p j‖^2 = liftQ (rebuild (List.finRange n) o B) i j
  rw [rebuild_cast]
  exact rebuild_fits _ _ _ List.mem_finRange

assert_kernel_only entries_iff
assert_kernel_only verifyM_steps
assert_kernel_only verifyM_iff
assert_kernel_only inspectM_steps
assert_kernel_only inspectM_iff
end TetraStereo.Combinatorics.UniversalStereo.Atlas
