import TetraStereo.Combinatorics.UniversalAtlasHybrid

/-!
# Arbitrary partial rational observations, including triangular tables

Fill a missing diagonal with zero. For a missing directed entry read the
reverse if present. Existing contradictory entries survive unchanged.
This is a constant-size lookup template, evaluated only on demand.
The outer branch is charged even on the empty label set.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonCage.Runtime

variable {n : ℕ} (O : Observations (Fin n)) (cs : List (Constraint (Fin n)))

def mirror (i j : Fin n) :=
  match O i j with
  | some q => some q
  | none => if i = j then some 0 else O j i

theorem mirror_iff : Feasible (mirror O) cs ↔ Feasible O cs := by
  constructor
  · rintro ⟨D,g,obs⟩
    exact ⟨D,g,fun i j d e => obs i j d (by simp [mirror,e])⟩
  rintro ⟨D,g,obs⟩
  obtain ⟨p,eq,_⟩ := id g
  refine ⟨D,g,?_⟩
  intro i j d h
  unfold mirror at h
  split at h
  · rename_i q e
    exact obs i j d (e.trans h)
  split at h
  · subst j
    have z := Option.some.inj h
    rw [← eq,← z]
    simp
  rw [← eq,norm_sub_rev,eq]
  exact obs j i d h

theorem mirror_available (o : Fin n)
    (half : ∀ i j, i < j → (O i j).isSome = true ∨ (O j i).isSome = true) :
    (availableM o (mirror O)).out = true := by
  have present (i j : Fin n) : (mirror O i j).isSome = true := by
    unfold mirror
    cases e : O i j with
    | some => rfl
    | none =>
      rcases lt_trichotomy i j with lt|rfl|gt
      · simpa [lt.ne,e] using half i j lt
      · simp
      simpa [gt.ne',e] using half j i gt
  exact (availableM_iff _ _).mpr fun _ _ _ => present _ _

def solveM : Meter Bool :=
  (unitOp (decide (0 < n))).next fun _ =>
    if h : 0 < n then runM ⟨0,h⟩ (mirror O) cs else fallbackM O cs

def solveCost :=
  (if h : 0 < n then runCost ⟨0,h⟩ (mirror O) cs else fallbackCost O cs) + 2

theorem solveM_iff : (solveM O cs).out = true ↔ Feasible O cs := by
  simp only [solveM,Meter.next]
  split
  · exact (runM_iff ..).trans (mirror_iff O cs)
  exact fallbackM_iff O cs

theorem solveM_five : (solveM O cs).out = true ↔
    ∃ T, (∀ i j d, O i j = some d → T i j = (d:ℝ)) ∧ ∃ b, Oriented T cs b 5 :=
  (solveM_iff O cs).trans (feasible_five O cs)

theorem solveM_steps : (solveM O cs).steps ≤ solveCost O cs := by
  simp only [solveM,Meter.next,unitOp,solveCost]
  split
  · rename_i h
    have a := runM_steps ⟨0,h⟩ (mirror O) cs
    omega
  have a := fallbackM_steps O cs
  omega

theorem solveM_half (hn : 0 < n)
    (half : ∀ i j, i < j → (O i j).isSome = true ∨ (O j i).isSome = true) :
    (solveM O cs).steps ≤ fastCost n cs.length + 2 := by
  simpa [solveCost,hn,runCost,mirror_available O ⟨0,hn⟩ half] using solveM_steps O cs

assert_kernel_only mirror_iff
assert_kernel_only mirror_available
assert_kernel_only solveM_iff
assert_kernel_only solveM_five
assert_kernel_only solveM_steps
assert_kernel_only solveM_half
end TetraStereo.Combinatorics.UniversalStereo.Atlas
