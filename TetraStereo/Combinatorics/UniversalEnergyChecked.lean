import TetraStereo.Combinatorics.UniversalEnergyAlgorithm
import TetraStereo.Combinatorics.UniversalEnergyCompactMeter

/-!
# Checked motion entry point

No promise of compactness or of admissible endpoints is required. On
compact inputs the result is a Boolean. A failed compactness check
returns none, a separate outcome. Both endpoints are part of the final
walk and are checked even for length zero.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open HexagonCage.Runtime

variable {α : Type} [DecidableEq α] [Fintype α] (D : Formula α)
  (p : Potential α) (a : ℚ) (xs : List α) (full : ∀ i, i ∈ xs)
  (x y : α → ℚ)

theorem runPathM_total (hc : IsCompact (below D p a)) :
    (runPathM D p a xs full hc x y).out = true ↔
      JoinedIn (below D p a) (realPoint x) (realPoint y) := by
  by_cases hx : realPoint x ∈ below D p a
  · exact runPathM_iff _ _ _ _ _ _ _ _ hx
  refine ⟨fun ht => (hx ?_).elim,fun h => (hx h.source_mem).elim⟩
  simp only [runPathM,reachJoinM_out D p a xs _ x y full] at ht
  have hpos : 0 < (scaleM D p a xs full hc).out := by rw [scaleM_out]; exact exactScale_pos ..
  obtain ⟨z,hz⟩ := (reach_iff D p a xs _ x y full hpos _).mp ht
  exact hz.1 ▸ hz.2.2.1 0

def checkPathM : Meter (Option Bool) :=
  let check := Scale.compactCheckM xs D p a
  if h : check.out = true then
    let hc := (Scale.compactCheckM_spec xs D p a full).1.mp h
    let walk := runPathM D p a xs full hc x y
    ⟨some walk.out,check.steps + walk.steps + 1⟩
  else ⟨none,check.steps + 1⟩

def checkedCost :=
  Scale.compactCost xs D p a +
    (if h : Scale.compactCheck xs D p a = true then
      walkCostTotal D p a xs full ((Scale.compactCheck_iff xs D p a full).mp h) x y
    else 0) + 1

theorem checkPathM_steps :
    (checkPathM D p a xs full x y).steps = checkedCost D p a xs full x y := by
  unfold checkPathM checkedCost
  dsimp only
  split <;> rename_i h <;> rw [Scale.compactCheckM_out] at h
  · rw [dif_pos h]
    simp only [Scale.compactCheckM_steps,runPathM_steps]
  rw [dif_neg h]
  simp only [Scale.compactCheckM_steps,add_zero]

def Verdict {X : Type} [TopologicalSpace X] (K : Set X) (u v : X) : Option Bool → Prop
  | none => ¬ IsCompact K
  | some b => IsCompact K ∧ (b = true ↔ JoinedIn K u v)

theorem checkPathM_spec :
    Verdict (below D p a) (realPoint x) (realPoint y) (checkPathM D p a xs full x y).out ∧
    (checkPathM D p a xs full x y).steps = checkedCost D p a xs full x y := by
  refine ⟨?_,checkPathM_steps ..⟩
  unfold checkPathM
  dsimp only
  split <;> rename_i h
  · exact ⟨(Scale.compactCheckM_spec xs D p a full).1.mp h,runPathM_total ..⟩
  exact fun hc => h ((Scale.compactCheckM_spec xs D p a full).1.mpr hc)

theorem checkPathM_some (hc : IsCompact (below D p a)) (b : Bool) :
    (checkPathM D p a xs full x y).out = some b ↔
      (b = true ↔ JoinedIn (below D p a) (realPoint x) (realPoint y)) := by
  have h := (checkPathM_spec D p a xs full x y).1
  cases e : (checkPathM D p a xs full x y).out with
  | none => rw [e] at h; exact (h hc).elim
  | some c =>
    rw [e] at h
    rw [← h.2]
    cases c <;> cases b <;> simp

assert_kernel_only runPathM_total
assert_kernel_only checkPathM_steps
assert_kernel_only checkPathM_spec
assert_kernel_only checkPathM_some
end TetraStereo.Combinatorics.Universal.Energy
