import TetraStereo.Combinatorics.UniversalPathTape
import TetraStereo.Combinatorics.UniversalPlaneSolve

/-!
# From arbitrary local hints to a total decision

Materialize the mirrored observation array once. Apply the supplied
rectangles, then call the earlier solver on the enriched array. There
is no correctness premise on the hints, the round count or the input.
Coverage gives a polynomial bound without assuming a feasible input.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path
open Atlas HexagonCage.Runtime
variable {n : ℕ} (qs : List (Instruction (Fin n))) (t : ℕ)
  (O : Observations (Fin n)) (cs : List (Constraint (Fin n)))

def initM : Meter (Observations (Fin n)) := ⟨mirror O,loop n (loop n 1)⟩

def enrichM := (initM O).next fun T => roundsM qs T t

theorem enrich_iff : Feasible (enrichM qs t O).out cs ↔ Feasible O cs :=
  (rounds_feasible qs (mirror O) t cs).trans (mirror_iff O cs)

def enrichCost (n jobs t : ℕ) := 2*n^2 + 2*n + 3 + t*(2*jobs+2)

theorem enrich_steps : (enrichM qs t O).steps = enrichCost n qs.length t := by
  simp only [enrichM,Meter.next,initM,roundsM_steps,enrichCost,loop]
  ring

def decideM := (enrichM qs t O).next fun D => Plane.solveM D cs

theorem decide_iff : (decideM qs t O cs).out = true ↔ Feasible O cs :=
  (Plane.solveM_iff _ cs).trans (enrich_iff qs t O cs)

theorem decide_five : (decideM qs t O cs).out = true ↔
    ∃ D, (∀ i j d, O i j = some d → D i j = (d:ℝ)) ∧ ∃ b, Oriented D cs b 5 :=
  (decide_iff qs t O cs).trans (feasible_five O cs)

theorem decide_steps :
    (decideM qs t O cs).steps ≤
      enrichCost n qs.length t + Plane.solveCost (enrichM qs t O).out cs + 1 := by
  simp only [decideM,Meter.next,enrich_steps]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Plane.solveM_steps _ _) _) _

theorem dense_exit (hn : 0 < n) (full : ∀ i j, Present O i j) :
    Plane.solveCost O cs = fastCost n cs.length + 4 := by
  let o : Fin n := ⟨0,hn⟩
  have h := mirror_available O o (fun i j _ => .inl (full i j))
  have hit : (Plane.probeM (mirror O) cs).out ≠ none := by
    change (if hp : 0 < n then
      (trialM (⟨0,hp⟩ : Fin n) (mirror O) cs).next fun pass =>
        if pass then unitOp (some true) else
          (availableM (⟨0,hp⟩ : Fin n) (mirror O)).localOp fun ready =>
            if ready then some false else none
      else unitOp none).out ≠ none
    unfold o at h
    rw [dif_pos hn]
    simp only [Meter.next,Meter.localOp,unitOp,h,if_true]
    split <;> simp
  simp [Plane.solveCost,hit]

def denseCost (n m jobs t : ℕ) := 1712*n^2 + 215*n + 4*m + 50 + t*(2*jobs+2)

theorem decide_dense (hn : 0 < n) (full : ∀ i j, Present (enrichM qs t O).out i j) :
    (decideM qs t O cs).steps ≤ denseCost n cs.length qs.length t := by
  apply (decide_steps qs t O cs).trans
  rw [dense_exit _ _ hn full]
  unfold denseCost enrichCost fastCost inspectCost
  exact le_of_eq (by ring)

theorem decide_covered {E : Fin n → Fin n → Prop} (hn : 0 < n)
    (cov : Covered qs (mirror O) t E) :
    (decideM qs t O cs).steps ≤ denseCost n cs.length qs.length t :=
  decide_dense qs t O cs hn (covers_all qs _ t cov)

assert_kernel_only enrich_iff
assert_kernel_only enrich_steps
assert_kernel_only decide_iff
assert_kernel_only decide_five
assert_kernel_only decide_steps
assert_kernel_only dense_exit
assert_kernel_only decide_dense
assert_kernel_only decide_covered
end TetraStereo.Combinatorics.UniversalStereo.Path
