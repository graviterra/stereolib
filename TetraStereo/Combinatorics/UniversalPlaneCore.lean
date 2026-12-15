import TetraStereo.Combinatorics.UniversalPlaneEdges
import TetraStereo.Combinatorics.UniversalPlaneResidualCost

/-!
# Solve sign assignments in a fixed three-row frame

First impose every pair observation, collision exclusion and length
interval by contracting the allowed sign pairs. Only representatives
still visible to a remaining request are searched. The branching
parameter is the length of this filtered input list, so duplicate
labels are allowed in both the correctness and cost statements.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
open HexagonCage.Runtime

variable {I : Type} [DecidableEq I] (F : Frame I) (xs : List I)
  (O : I → I → Option ℚ) (cs : List (Constraint I))

def coreM : Meter Bool :=
  (F.edgeM xs O cs).next fun es =>
  (restM cs).next fun rest =>
  (reduceM xs es).next fun reduced =>
    (unitOp reduced.1).and (F.solveRestM xs rest reduced.2)

theorem coreM_iff (full : ∀ i, i ∈ xs) :
    (F.coreM xs O cs).out = true ↔ ∃ f : I → Bool, Realizes cs (F.pose f) ∧
      ∀ i j d, O i j = some d → ‖F.pose f i - F.pose f j‖^2 = (d : ℝ) := by
  simp only [coreM, Meter.next, Meter.and, Meter.both, unitOp, Bool.and_eq_true,
    solveRestM_iff _ _ _ _ full]
  rw [reduceM_iff xs _ full (fun f => ∀ c ∈ (restM cs).out, c.Holds (F.pose f))]
  exact exists_congr (F.edgeM_iff xs O cs full)

def rank : ℕ :=
  (F.visibleM xs (restM cs).out (reduceM xs (F.edgeM xs O cs).out).out.2).out.length

theorem rank_le : F.rank xs O cs ≤ xs.length :=
  F.visibleM_length xs _ _

theorem rank_zero (h : ∀ c ∈ cs, IsLength c = true) : F.rank xs O cs = 0 := by
  rw [rank, restM_nil cs h, visibleM_nil, List.length_nil]

def coreCost (n m k : ℕ) : ℕ :=
  4*n^2 + 4*n + 5*m + 12 + (n^2 + m)*(10*n + 28) + restCost n m n k

theorem coreCost_mono (n m : ℕ) {k r : ℕ} (h : k ≤ r) : coreCost n m k ≤ coreCost n m r := by
  unfold coreCost restCost leafCost loop
  gcongr
  norm_num

theorem coreM_steps :
    (F.coreM xs O cs).steps ≤ coreCost xs.length cs.length (F.rank xs O cs) := by
  let es := (F.edgeM xs O cs).out
  let t := (reduceM xs es).out.2
  have len : t.length = xs.length := reduceM_length xs es
  have rest : (F.solveRestM xs (restM cs).out t).steps ≤
      restCost xs.length cs.length xs.length (F.rank xs O cs) := by
    apply (F.solveRestM_steps xs (restM cs).out t).trans
    rw [len]
    change restCost _ _ _ (F.rank xs O cs) ≤ _
    have hm := restM_length cs
    unfold restCost keysCost leafCost loop
    gcongr
  have edge := F.edgeM_steps xs O cs
  have count := Nat.mul_le_mul_right (10*xs.length+28) (F.edgeM_length xs O cs)
  unfold t es at rest
  simp only [coreM, Meter.next, Meter.and, Meter.both, unitOp, coreCost, restM_steps,
    reduceM_steps]
  omega

assert_kernel_only coreM_iff
assert_kernel_only coreM_steps
assert_kernel_only rank_le
assert_kernel_only rank_zero
assert_kernel_only coreCost_mono

end TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
