import TetraStereo.Combinatorics.UniversalPlaneCore
import TetraStereo.Combinatorics.UniversalPlaneChoose
import TetraStereo.Combinatorics.UniversalPlaneGeometry
import TetraStereo.Combinatorics.UniversalAtlasSolve

/-!
# Exact decision by three common rows

A single nondegenerate measured frame eliminates all continuous
variables. In its absence the general solver remains available.
No sign, consistency, symmetry or realizability promise is required.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane
open Atlas HexagonCage.Runtime Universal.Flip.Fan

theorem ready_iff {I : Type} [DecidableEq I] (F : Frame I) (xs : List I)
    (O : Observations I) (cs : List (Constraint I)) (full : ∀ i, i ∈ xs)
    (r : Ready O F) : (F.coreM xs O cs).out = true ↔ Feasible O cs := by
  rw [F.coreM_iff xs O cs full]
  constructor
  · rintro ⟨f,ok,obs⟩
    exact ⟨_,⟨F.pose f,fun _ _ => rfl,ok⟩,obs⟩
  rintro ⟨D,⟨p,eq,inj,ok⟩,obs⟩
  have rows : F.Reads p := by
    intro j hj i
    rw [norm_sub_rev,eq,obs j i _ (r.2.2 j hj i)]
  obtain ⟨f,d,c⟩ := F.normalize r.1 r.2.1 rows
  refine ⟨f,⟨?_,fun t h => c t (ok t h)⟩,fun i j q e =>
    (d i j).trans ((eq i j).trans (obs i j q e))⟩
  intro i j e
  have a := d i j
  rw [e,sub_self,norm_zero] at a
  exact inj (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (a.symm.trans (by norm_num)))))

variable {n : ℕ} (O : Observations (Fin n)) (cs : List (Constraint (Fin n)))

def rowsM : Meter Bool :=
  (tipIndicesM n).next fun xs =>
  (chooseM xs O).next fun chosen =>
    match chosen with
    | some F => F.coreM xs O cs
    | none => fallbackM O cs

theorem rowsM_iff : (rowsM O cs).out = true ↔ Feasible O cs := by
  simp only [rowsM,Meter.next,tipIndicesM_out]
  split
  · next F e => exact ready_iff F _ O cs List.mem_finRange (chooseM_hit _ _ List.mem_finRange e)
  exact fallbackM_iff O cs

def rowsCost := n + 3 + chooseCost n +
  match (chooseM (List.finRange n) O).out with
  | none => fallbackCost O cs
  | some F => Frame.coreCost n cs.length (F.rank (List.finRange n) O cs)

theorem rowsM_steps : (rowsM O cs).steps ≤ rowsCost O cs := by
  have a := chooseM_steps (List.finRange n) O
  rw [List.length_finRange] at a
  simp only [rowsM,Meter.next,tipIndicesM_steps,tipIndicesM_out,rowsCost]
  cases (chooseM (List.finRange n) O).out with
  | some F =>
    have b := F.coreM_steps (List.finRange n) O cs
    rw [List.length_finRange] at b
    dsimp only
    omega
  | none =>
    have b := fallbackM_steps O cs
    dsimp only
    omega

theorem rowsCost_length (tri : HasTriangle O)
    (short : ∀ c ∈ cs, Frame.IsLength c = true) :
    rowsCost O cs = n + 3 + chooseCost n + Frame.coreCost n cs.length 0 := by
  have ne := mt (chooseM_none (List.finRange n) O List.mem_finRange).mp (not_not.mpr tri)
  unfold rowsCost
  split
  · contradiction
  next F _ => rw [F.rank_zero _ _ _ short]

assert_kernel_only ready_iff
assert_kernel_only rowsM_iff
assert_kernel_only rowsM_steps
assert_kernel_only rowsCost_length
end TetraStereo.Combinatorics.UniversalStereo.Plane
