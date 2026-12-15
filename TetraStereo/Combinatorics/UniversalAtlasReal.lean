import TetraStereo.Combinatorics.UniversalAtlasSolve
import TetraStereo.Combinatorics.UniversalAtlasIrrational

/-!
# An unavoidable real branch

Even after restoring reverse readings and diagonal zeros, neither
early exit is available for these three rational rows. Exact real
elimination must accept. This is a proof from the decision theorem,
without executing elimination on the expanded five-site formula.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.IrrationalRows

theorem no_trial (o : Label) : (trialM o (mirror O) []).out ≠ true := by
  intro ok
  obtain ⟨obs,g⟩ := (inspectM_iff o (mirror O) (zeroFill (mirror O)) []).mp ok
  exact no_rational ⟨_,fun i j d e => obs i j d (by simp [mirror,e]),g⟩

theorem no_shortcut (o : Label) : (availableM o (mirror O)).out ≠ true :=
  fun h => no_trial o (trial_complete o (mirror O) [] h
    ((mirror_iff O []).mpr real_completion))

private theorem slow {n : ℕ} {u : Fin n} {R : Observations (Fin n)}
    (miss : (trialM u R []).out ≠ true) (lack : (availableM u R).out ≠ true) :
    (runM u R []).out = (fallbackM R []).out ∧
    (runM u R []).steps = (trialM u R []).steps +
      ((availableM u R).steps + (fallbackM R []).steps + 1) + 1 := by
  simp only [runM,HexagonCage.Runtime.Meter.next]
  rw [if_neg miss,if_neg lack]
  exact ⟨rfl,rfl⟩

theorem real_branch (o : Label) :
    (runM o (mirror O) []).out = (fallbackM (mirror O) []).out ∧
    (runM o (mirror O) []).steps = (trialM o (mirror O) []).steps +
      ((availableM o (mirror O)).steps + (fallbackM (mirror O) []).steps + 1) + 1 :=
  slow (no_trial o) (no_shortcut o)

theorem acceptance : (solveM O []).out = true ∧
    ∀ o : Label, ¬ ∃ w, (packetM o [] O w).out = true :=
  ⟨(solveM_iff O []).mpr real_completion,no_packet⟩

assert_kernel_only no_trial
assert_kernel_only no_shortcut
assert_kernel_only real_branch
assert_kernel_only acceptance
end TetraStereo.Combinatorics.UniversalStereo.Atlas.IrrationalRows
