import TetraStereo.Combinatorics.UniversalEnergyJoinWalk
import TetraStereo.Combinatorics.UniversalEnergyScan
import TetraStereo.Combinatorics.UniversalEnergyScaleMeter
import TetraStereo.Combinatorics.UniversalEnergyStepsMeter
import TetraStereo.Combinatorics.UniversalEnergyPackingReach

/-!
# A measured algorithm for paths at the exact threshold

The search finds the first certified reciprocal scale, then the exact
packing number at that scale. At a reliable scale only N links are needed.
The cost includes every failure of either search, every success and the
final bounded walk. Compactness and endpoint guards are handled separately.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open HexagonCage.Runtime

variable {α : Type} [DecidableEq α] (D : Formula α) (p : Potential α)
  (a : ℚ) (xs : List α)

def trial (i : ℕ) := (unitOp (scaleAt i)).next (Scale.certM xs D p a)

theorem trial_out (i : ℕ) : (trial D p a xs i).out = Scale.cert xs D p a (scaleAt i) := by
  simp only [trial,Meter.next,unitOp,Scale.certM_out]

def trialCost (i : ℕ) := 1 + Scale.certCost xs D p a (scaleAt i) + 1

theorem trial_steps (i : ℕ) : (trial D p a xs i).steps = trialCost D p a xs i := by
  simp only [trial,Meter.next,unitOp,Scale.certM_steps,trialCost]

def stopTrial (ε : ℚ) (i : ℕ) :=
  ((unitOp (i+1)).next (packJoinM D p a xs ε)).localOp (!·)

theorem stopTrial_out (full : ∀ i, i ∈ xs) (ε : ℚ) (i : ℕ) :
    (stopTrial D p a xs ε i).out = !pack D p a xs ε (i+1) := by
  simp only [stopTrial,Meter.next,Meter.localOp,unitOp,packJoinM_out D p a xs ε full]

def stopCost (ε : ℚ) (i : ℕ) := 1 + packJoinCost D p a xs ε (i+1) + 1 + 1

theorem stopTrial_steps (ε : ℚ) (i : ℕ) :
    (stopTrial D p a xs ε i).steps = stopCost D p a xs ε i := by
  simp only [stopTrial,Meter.next,Meter.localOp,unitOp,packJoinM_steps,stopCost]

variable [Fintype α] (full : ∀ i, i ∈ xs) (hc : IsCompact (below D p a))
  (x y : α → ℚ)

def scaleM := (search (trial D p a xs) (fun i => Scale.cert xs D p a (scaleAt i))
  (Scale.exists_cert xs D p a full hc) (trial_out D p a xs)).localOp scaleAt

theorem scaleM_out : (scaleM D p a xs full hc).out = exactScale D p a xs full hc := by
  simp only [scaleM,Meter.localOp,search_out,exactScale,scaleIndex,scaleAt]

theorem scaleM_steps : (scaleM D p a xs full hc).steps =
    scanCost (trialCost D p a xs) (scaleIndex D p a xs full hc) + 1 := by
  simp only [scaleM,Meter.localOp,search_steps _ _ _ _ _ (trial_steps D p a xs),scaleIndex,
    scaleAt]

variable (ε : ℚ) (he : 0 < ε)

include full hc he in
theorem stop_exists : ∃ n, (!pack D p a xs ε (n+1)) = true := by
  simpa only [Bool.not_eq_true'] using pack_stops D p a xs full hc ε he

def capM := search (stopTrial D p a xs ε) (fun i => !pack D p a xs ε (i+1))
  (stop_exists D p a xs full hc ε he) (stopTrial_out D p a xs full ε)

theorem capM_out : (capM D p a xs full hc ε he).out = capacity D p a xs full hc ε he := by
  rw [capM,search_out,capacity]
  apply le_antisymm <;> apply Nat.find_min'
  · simpa using Nat.find_spec (pack_stops D p a xs full hc ε he)
  simpa using Nat.find_spec (stop_exists D p a xs full hc ε he)

theorem capM_steps : (capM D p a xs full hc ε he).steps =
    scanCost (stopCost D p a xs ε) (capacity D p a xs full hc ε he) := by
  rw [← capM_out,capM,search_out]
  exact search_steps _ _ _ _ _ (stopTrial_steps D p a xs ε)

/-- The positive scale proof used by the second search is erased. -/
def runPathM :=
  let scale := scaleM D p a xs full hc
  have hp : 0 < scale.out := (scaleM_out D p a xs full hc).symm ▸ exactScale_pos D p a xs full hc
  let count := capM D p a xs full hc scale.out hp
  let result := reachJoinM D p a xs scale.out x y count.out
  (⟨result.out,scale.steps + count.steps + result.steps + 2⟩ : Meter Bool)

def walkCostTotal :=
  let r := exactScale D p a xs full hc
  let n := capacity D p a xs full hc r (exactScale_pos D p a xs full hc)
  scanCost (trialCost D p a xs) (scaleIndex D p a xs full hc) + 1 +
    scanCost (stopCost D p a xs r) n + reachJoinCost D p a xs r x y n + 2

theorem runPathM_steps :
    (runPathM D p a xs full hc x y).steps = walkCostTotal D p a xs full hc x y := by
  simp only [runPathM,walkCostTotal,scaleM_steps,capM_steps,reachJoinM_steps,capM_out]
  generalize_proofs hp
  revert hp
  rw [scaleM_out]
  exact fun _ => rfl

theorem runPathM_iff (hx : realPoint x ∈ below D p a) :
    (runPathM D p a xs full hc x y).out = true ↔
      JoinedIn (below D p a) (realPoint x) (realPoint y) := by
  simp only [runPathM,reachJoinM_out D p a xs _ x y full,capM_out]
  generalize_proofs hp
  revert hp
  rw [scaleM_out,path_component _ _ _ _ full hc hx]
  intro he'
  rw [reach_iff _ _ _ _ _ _ _ full he']
  exact ⟨fun ⟨_,hz⟩ => (exactScale_reliable D p a xs full hc).component hc hz,
    fun hy => connected_reach hx hy (by exact_mod_cast he')
      (capacity_spec D p a xs full hc _ he')⟩

assert_kernel_only scaleM_steps
assert_kernel_only capM_steps
assert_kernel_only runPathM_steps
assert_kernel_only runPathM_iff
end TetraStereo.Combinatorics.Universal.Energy
