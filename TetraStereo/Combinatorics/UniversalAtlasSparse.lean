import TetraStereo.Combinatorics.UniversalAtlasSolve

/-!
# Agreement on four adaptive rows decides arbitrary partial data

Choose four rows of any rational table B by the explicit adaptive
policy. Supply those rows as read after normalization (direct entries
override reverse entries), plus any further observations. The solver
stays on the fast path. It accepts exactly
when reconstruction from B meets every observation and request.
There is no Euclidean promise on B. For a valid table, if all additional
observations agree with it, the decision
transfers from full to sparse data for every request list.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open Adaptive

variable {n : ℕ} (hn : 0 < n) (O : Observations (Fin n)) (B : Adaptive.Table (Fin n))
  (cs : List (Constraint (Fin n)))

def HasRows :=
  ∀ k < 4, ∀ j, let i := ask (List.finRange n) ⟨0,hn⟩ B k
                mirror O i j = some (B i j)

theorem row_transfer (h : HasRows hn O B) :
    (availableM ⟨0,hn⟩ (mirror O)).out = true ∧
    rebuild (List.finRange n) ⟨0,hn⟩ (zeroFill (mirror O)) =
      rebuild (List.finRange n) ⟨0,hn⟩ B := by
  let xs := List.finRange n
  let o : Fin n := ⟨0,hn⟩
  let A := zeroFill (mirror O)
  have rows (k) (hk : k < 4) : A (ask xs o B k) = B (ask xs o B k) := by
    funext j
    exact congrArg (fun x : Option ℚ => x.getD 0) (h k hk j)
  constructor
  · apply (availableM_iff _ _).mpr
    intro k hk j
    have e : ask xs o A k = ask xs o B k := by
      cases k with
      | zero => rfl
      | succ k => exact (ask_agrees xs o B A k
          (fun l hl => rows l (lt_trans hl hk))).1
    change (mirror O (ask xs o A k) j).isSome = true
    rw [e,show mirror O (ask xs o B k) j = some _ from h k hk j]
    rfl
  exact congrArg distances (ask_agrees xs o B A 3 rows).2

theorem solveM_sparse (h : HasRows hn O B) :
    let T := rebuild (List.finRange n) ⟨0,hn⟩ B
    ((solveM O cs).out = true ↔ Matches (mirror O) T ∧ Global (liftQ T) cs) ∧
      (solveM O cs).steps ≤ fastCost n cs.length + 2 := by
  have avail := (row_transfer hn O B h).1
  have same := (row_transfer hn O B h).2
  constructor
  · rw [solveM_iff,← mirror_iff]
    have trial : Feasible (mirror O) cs ↔ (trialM ⟨0,hn⟩ (mirror O) cs).out = true :=
      ⟨trial_complete _ _ _ avail,trial_sound _ _ _⟩
    rw [trial,trialM,inspectM_iff]
    simp only [same]
  simpa [solveCost,hn,runCost,avail] using solveM_steps O cs

theorem sparse_dense (h : HasRows hn O B) (pose : MetricPose (liftQ B))
    (obs : Matches O B) : (solveM O cs).out = (denseM ⟨0,hn⟩ B cs).out := by
  have eq : rebuild (List.finRange n) ⟨0,hn⟩ B = B := by
    apply liftQ_injective
    rw [rebuild_cast]
    exact ((metric_iff_rebuild List.mem_finRange _).mp pose).2
  apply Bool.eq_iff_iff.mpr
  rw [denseM_iff]
  constructor
  · intro ok
    simpa only [eq] using (((solveM_sparse hn O B cs h).1).mp ok).2
  intro g
  exact (solveM_iff O cs).mpr ⟨_,g,fun i j d e =>
    congrArg (fun q : ℚ => (q:ℝ)) (obs i j d e)⟩

assert_kernel_only row_transfer
assert_kernel_only solveM_sparse
assert_kernel_only sparse_dense
end TetraStereo.Combinatorics.UniversalStereo.Atlas
