import TetraStereo.Combinatorics.UniversalCellThresholdMain

/-!
# Checked symbolic threshold reports

A successful report returns a classification and a quantifier-free
formula for the endpoint. Evaluating that formula at a rational number
tests exact equality. An invalid family is distinct from an empty one.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Set

variable (f : Formula Unit)

/-- The guard rejects downward, nonmonotone and unbounded-below
nonempty families. -/
def thresholdReport : Option (Threshold × Formula Unit) :=
  if validThreshold f then some (classify f,boundary f) else none

def ReportSpec (tag : Threshold) (endpoint : Formula Unit) : Prop :=
  match tag with
  | .unreachable => ray f = ∅ ∧ ray endpoint = ∅
  | .attained => ∃ c : ℝ, ray f = Ici c ∧ ray endpoint = {c}
  | .unattained => ∃ c : ℝ, ray f = Ioi c ∧ ray endpoint = {c}

theorem classify_spec (up : Upward f) (hb : BddBelow (ray f)) :
    ReportSpec f (classify f) (boundary f) := by
  cases h : classify f with
  | unreachable =>
    have he := (classify_unreachable_iff f).mp h
    refine ⟨he,?_⟩
    ext c
    rw [boundary_iff f up hb,he]
    simp
  | attained =>
    have hs := (classify_attained_iff f up hb).mp h
    have hn : (ray f).Nonempty := ⟨_,(classify_attained_iff_mem f up hb).mp h⟩
    exact ⟨_,hs,ray_boundary f up hb hn⟩
  | unattained =>
    exact ⟨_,(classify_unattained_iff f up hb).mp h,
      ray_boundary f up hb ((classify_unattained_iff_notMem f up hb).mp h).1⟩

theorem thresholdReport_spec :
    match thresholdReport f with
    | none => ¬ (Upward f ∧ BddBelow (ray f))
    | some (tag,endpoint) => ReportSpec f tag endpoint := by
  unfold thresholdReport
  by_cases h : validThreshold f = true
  · rw [if_pos h]
    obtain ⟨up,hb⟩ := (validThreshold_iff f).mp h
    exact classify_spec f up hb
  rw [if_neg h]
  exact fun hv => h ((validThreshold_iff f).mpr hv)

assert_kernel_only classify_spec
assert_kernel_only thresholdReport_spec

end TetraStereo.Combinatorics.Universal.Cell
