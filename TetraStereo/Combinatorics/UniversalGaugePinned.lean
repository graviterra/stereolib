import TetraStereo.Combinatorics.UniversalGaugeMinimum
import TetraStereo.Combinatorics.UniversalGaugeLogicPins

/-!
# Exact minimum tolerance under simultaneous literal requirements

Every pin query reuses the same closed matrix. For pins u and v,
the entry in row u and column opp v is the threshold for forbidding
paths from u to opp v. Include u = v. A zero-length path persists at
every finite tolerance, so contradictory pins are checked separately.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge

open Relation
variable {I W : Type}

def NoOpposites (ps : List (Lit I)) := ∀ u ∈ ps, ∀ v ∈ ps, u ≠ opp v

def pinPeak (o : Ops W) (Z : Grid (Lit I) W) (ps : List (Lit I)) :=
  peak o (fun u => peak o (fun v => Z u (opp v)) ps) ps

def pinnedCritical (o : Ops W) (Z : Grid (Lit I) W) (ls ps : List (Lit I)) :=
  o.hi (critical o Z ls) (pinPeak o Z ps)

variable {o : Ops W} {val : W → ℝ} {D Z : Grid (Lit I) W} {ε : ℝ}
  {ls ps : List (Lit I)} {x : I → Bool}

theorem Pins.noOpposites (h : Pins x ps) : NoOpposites ps := by
  rintro _ hu v hv rfl
  exact (chosen_opp x v).mp (h _ hu) (h v hv)

theorem contradictory (bad : ¬ NoOpposites ps) : ¬ ∃ x, Pins x ps :=
  fun ⟨_,h⟩ => bad h.noOpposites

theorem pinPeak_le (h : Interprets o val) :
    val (pinPeak o Z ps) ≤ ε ↔ 0 ≤ ε ∧ ∀ u ∈ ps, ∀ v ∈ ps, val (Z u (opp v)) ≤ ε := by
  simp only [pinPeak,peak_le h]
  exact and_congr_right fun he => ⟨fun z u hu => (z u hu).2,fun z u hu => ⟨he,z u hu⟩⟩

theorem compatible_iff (h : Interprets o val) (cover : ∀ u, u ∈ ls) :
    Compatible (Arc val ε D) ps ↔
      NoOpposites ps ∧ ∀ u ∈ ps, ∀ v ∈ ps, val (close o D ls u (opp v)) ≤ ε := by
  simp only [Compatible,← close_iff h cover,not_or,Arc,not_lt]
  exact ⟨fun good => ⟨fun u hu v hv => (good u hu v hv).1,
    fun u hu v hv => (good u hu v hv).2⟩,fun ⟨separate,bound⟩ u hu v hv =>
      ⟨separate u hu v hv,bound u hu v hv⟩⟩

theorem pinnedCritical_iff (h : Interprets o val) (cover : ∀ u, u ∈ ls) :
    NoOpposites ps ∧ val (pinnedCritical o (close o D ls) ls ps) ≤ ε ↔
      0 ≤ ε ∧ Clear (Arc val ε D) ∧ Compatible (Arc val ε D) ps := by
  rw [pinnedCritical,h.hi,max_le_iff,critical_iff h cover,pinPeak_le h,
    compatible_iff h cover]
  tauto

theorem pinned_iff (h : Interprets o val) (cover : ∀ u, u ∈ ls)
    (dual : Dual (Arc val ε D)) :
    NoOpposites ps ∧ val (pinnedCritical o (close o D ls) ls ps) ≤ ε ↔
      0 ≤ ε ∧ ∃ x, Models (Arc val ε D) x ∧ Pins x ps := by
  rw [pins_iff dual]
  exact pinnedCritical_iff h cover

section
variable [DecidableEq I]

def pinnedBest (o : Ops W) (Z : Grid (Lit I) W) (ls ps : List (Lit I)) :=
  let t := pinnedCritical o Z ls ps
  (t,decodePins (reachable o Z t) ls ps)

theorem pinnedBest_sound (h : Interprets o val) (cover : ∀ u, u ∈ ls)
    (dual : ∀ ε, Dual (Arc val ε D)) (consistent : NoOpposites ps) :
    let b := pinnedBest o (close o D ls) ls ps
    0 ≤ val b.1 ∧ Models (Arc val (val b.1) D) b.2 ∧ Pins b.2 ps := by
  have ok := (pinnedCritical_iff (D := D) h cover).mp ⟨consistent,le_rfl⟩
  exact ⟨ok.1,decodePins_models (dual _) (reachable_exact h cover _) cover ok.2.1 ok.2.2⟩

def checkPins (ps : List (Lit I)) : Bool :=
  ps.all fun u => ps.all fun v => decide (u ≠ opp v)

theorem checkPins_iff : checkPins ps = true ↔ NoOpposites ps := by
  simp only [checkPins,List.all_eq_true,decide_eq_true_eq,NoOpposites]

/-- The option protects callers from using a numerical bound for
opposite pins. Its second argument is the previously closed matrix. -/
def queryPins (o : Ops W) (Z : Grid (Lit I) W) (ls ps : List (Lit I)) :=
  if checkPins ps then some (pinnedBest o Z ls ps) else none

theorem queryPins_none : queryPins o Z ls ps = none ↔ ¬ NoOpposites ps := by
  simp [queryPins,checkPins_iff]

theorem queryPins_some {b : W × (I → Bool)} :
    queryPins o Z ls ps = some b ↔ NoOpposites ps ∧ pinnedBest o Z ls ps = b := by
  simp [queryPins,checkPins_iff]

theorem queryPins_impossible (h : Interprets o val) (cover : ∀ u, u ∈ ls)
    (dual : ∀ ε, Dual (Arc val ε D)) :
    queryPins o (close o D ls) ls ps = none ↔
      ¬ ∃ (ε : ℝ) (x : I → Bool), Models (Arc val ε D) x ∧ Pins x ps := by
  rw [queryPins_none]
  constructor
  · exact fun bad ⟨_,_,_,pin⟩ => bad pin.noOpposites
  intro impossible consistent
  have ok := pinnedBest_sound h cover dual consistent
  exact impossible ⟨_,_,ok.2⟩

end
assert_kernel_only contradictory
assert_kernel_only pinPeak_le
assert_kernel_only compatible_iff
assert_kernel_only pinnedCritical_iff
assert_kernel_only pinned_iff
assert_kernel_only pinnedBest_sound
assert_kernel_only checkPins_iff
assert_kernel_only queryPins_none
assert_kernel_only queryPins_some
assert_kernel_only queryPins_impossible
end TetraStereo.Combinatorics.UniversalStereo.Gauge
