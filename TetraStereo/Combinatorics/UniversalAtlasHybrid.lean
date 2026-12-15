import TetraStereo.Combinatorics.UniversalAtlasAvailable
import TetraStereo.Combinatorics.UniversalAtlasFallback

/-!
# Exact decision with a certified early exit

A candidate reconstructed with zero padding may pass even with
missing pivot rows. Failure of the candidate is decisive only with
sufficient rows. All remaining cases go to real elimination.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonCage.Runtime
variable {n : ℕ} (o : Fin n) (O : Observations (Fin n)) (cs : List (Constraint (Fin n)))

def trialM := inspectM o O (zeroFill O) cs

theorem trial_sound (ok : (trialM o O cs).out = true) : Feasible O cs := by
  obtain ⟨obs,g⟩ := (inspectM_iff o O (zeroFill O) cs).mp ok
  exact ⟨_,g,fun i j d e => congrArg (fun q : ℚ => (q:ℝ)) (obs i j d e)⟩

theorem trial_complete (ok : (availableM o O).out = true) (existsPose : Feasible O cs) :
    (trialM o O cs).out = true := by
  obtain ⟨D,g,obs⟩ := existsPose
  obtain ⟨p,eq,inj,_⟩ := id g
  have force := available_forces ok ⟨p,eq,inj⟩ obs
  apply (inspectM_iff o O (zeroFill O) cs).mpr
  exact ⟨fun i j d e => Rat.cast_injective
    ((congrFun (congrFun force i) j).trans (obs i j d e)),force.symm ▸ g⟩

def runM : Meter Bool :=
  (trialM o O cs).next fun found =>
    if found then unitOp true else
      (availableM o O).next fun forced =>
        if forced then unitOp false else fallbackM O cs

theorem runM_iff : (runM o O cs).out = true ↔ Feasible O cs := by
  simp only [runM,Meter.next]
  split_ifs with h a
  · exact iff_of_true rfl (trial_sound o O cs h)
  · exact iff_of_false Bool.false_ne_true (mt (trial_complete o O cs a) h)
  exact fallbackM_iff O cs

theorem runM_five : (runM o O cs).out = true ↔
    ∃ T, (∀ i j d, O i j = some d → T i j = (d:ℝ)) ∧ ∃ b, Oriented T cs b 5 :=
  (runM_iff o O cs).trans (feasible_five O cs)

def fastCost (n m : ℕ) := inspectCost n m + 15*n + 20

def runCost := fastCost n cs.length +
  if (trialM o O cs).out = true ∨ (availableM o O).out = true then 0 else fallbackCost O cs

theorem runM_steps : (runM o O cs).steps ≤ runCost o O cs := by
  have t : (trialM o O cs).steps ≤ inspectCost n cs.length := inspectM_steps ..
  have a := availableM_steps o O
  have f := fallbackM_steps O cs
  by_cases h : (trialM o O cs).out = true
  · simp only [runM,Meter.next,h,if_true,runCost,true_or,unitOp,fastCost]
    omega
  by_cases b : (availableM o O).out = true <;>
    simp only [runM,Meter.next,h,b,Bool.false_eq_true,if_false,if_true,runCost,false_or,unitOp,fastCost] <;> omega

theorem runM_fast (h : (availableM o O).out = true) :
    (runM o O cs).steps ≤ fastCost n cs.length := by
  simpa [runCost,h] using runM_steps o O cs

assert_kernel_only trial_sound
assert_kernel_only trial_complete
assert_kernel_only runM_iff
assert_kernel_only runM_five
assert_kernel_only runM_steps
assert_kernel_only runM_fast
end TetraStereo.Combinatorics.UniversalStereo.Atlas
