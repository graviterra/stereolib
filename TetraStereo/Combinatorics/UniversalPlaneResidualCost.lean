import TetraStereo.Combinatorics.UniversalPlaneResidual

/-!
# Work after parity contraction

There is one binary branch per distinct relevant representative for
a duplicate-free input list. Each tested hand or other non-pair
request uses at most four representative and partial-word lookups.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
open Universal.Flip.Fan HexagonCage.Runtime Atlas
variable {I : Type} [DecidableEq I] (F : Frame I) (xs : List I)
  (cs : List (Constraint I)) (t : Parity.Rows I)

def keysCost (n m l : ℕ) := loop n (loop m (loop 4 (3*l+2)))
def leafCost (l m k : ℕ) := loop m (loop 4 (3*l + 2*k + 6) + 1)
def restCost (n m l k : ℕ) := keysCost n m l + 2^k * (leafCost l m k + 5) + 1

theorem visibleM_steps :
    (F.visibleM xs cs t).steps ≤ keysCost xs.length cs.length t.length := by
  apply cells_le le_rfl
  intro i _
  apply cells_le le_rfl
  intro c _
  apply cells_le (support_length c)
  intro j _
  simp only [Meter.localOp,Parity.readM_steps]
  omega

theorem testM_steps (w : Word I) :
    (F.testM cs t w).steps ≤ leafCost t.length cs.length w.length := by
  apply cells_le le_rfl
  intro c _
  apply Nat.add_le_add_right
  apply cells_le (support_length c)
  intro i _
  simp only [Meter.localOp,Meter.next,sampleM,bitM_steps,Parity.readM_steps]
  omega

theorem solveRestM_steps : (F.solveRestM xs cs t).steps ≤
    restCost xs.length cs.length t.length (F.visibleM xs cs t).out.length := by
  let ks := (F.visibleM xs cs t).out
  have a := F.visibleM_steps xs cs t
  have b := branchM_steps (F.testM cs t) ks [] (leafCost t.length cs.length ks.length)
    (by intro v h; simpa only [h,List.length_nil,Nat.add_zero] using F.testM_steps cs t v)
  unfold ks at b
  simp only [solveRestM,Meter.next,restCost]
  omega

theorem visibleM_nil : (F.visibleM xs [] t).out = [] := by
  simp [visibleM,select,forAny]

theorem visibleM_length :
    (F.visibleM xs cs t).out.length ≤ xs.length := List.length_filter_le ..

assert_kernel_only visibleM_steps
assert_kernel_only testM_steps
assert_kernel_only solveRestM_steps
assert_kernel_only visibleM_nil
assert_kernel_only visibleM_length
end TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
