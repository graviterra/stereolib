import TetraStereo.Combinatorics.UniversalCellThresholdBase

/-!
# Exact classification of an upward family of thresholds

An optional guard checks the order hypotheses. The three outcomes
specify the entire accepted set, including whether the endpoint
itself is feasible.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Set

variable (f : Formula Unit)

/-- A nonempty input must have a boundary. By the defining universal
property that is already enough to check both order hypotheses. -/
def validThreshold : Bool := !(decideSat [()] f) || decideSat [()] (boundary f)

theorem validThreshold_iff :
    validThreshold f = true ↔ Upward f ∧ BddBelow (ray f) := by
  simp only [validThreshold,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,unit_sat_iff]
  constructor
  · rintro (hn|⟨c,hc⟩)
    · exact ⟨fun x _ _ hx => (hn ⟨x,hx⟩).elim,0,fun x hx => (hn ⟨x,hx⟩).elim⟩
    have h := (boundary_spec f c).mp hc
    refine ⟨?_,c,fun t ht => (h t).1 ht⟩
    intro x y hxy hx
    rcases hxy.eq_or_lt with rfl|hlt
    · exact hx
    exact (h y).2 (((h x).1 hx).trans_lt hlt)
  rintro ⟨up,hb⟩
  by_cases hn : (ray f).Nonempty
  · exact Or.inr ⟨_,(boundary_iff f up hb _).mpr ⟨hn,rfl⟩⟩
  exact Or.inl hn

theorem classify_attained_iff_mem (up : Upward f) (hb : BddBelow (ray f)) :
    classify f = .attained ↔ sInf (ray f) ∈ ray f := by
  rw [classify,← boundary_accepted_iff f up hb]
  split
  · split
    · exact iff_of_true rfl (by assumption)
    exact iff_of_false (by simp) (by assumption)
  rename_i hn
  exact iff_of_false (by simp) (fun h => hn ((unit_sat_iff f).mpr
    ⟨_,(boundary_accepted_iff f up hb).mp h⟩))

theorem classify_unattained_iff_notMem (up : Upward f) (hb : BddBelow (ray f)) :
    classify f = .unattained ↔ (ray f).Nonempty ∧ sInf (ray f) ∉ ray f := by
  rw [classify,← unit_sat_iff f,← boundary_accepted_iff f up hb]
  split
  · split
    · rename_i h
      exact iff_of_false (by simp) (fun hv => hv.2 h)
    exact iff_of_true rfl ⟨by assumption,by assumption⟩
  rename_i hn
  exact iff_of_false (by simp) (fun hv => hn hv.1)

theorem classify_attained_iff (up : Upward f) (hb : BddBelow (ray f)) :
    classify f = .attained ↔ ray f = Ici (sInf (ray f)) := by
  rw [classify_attained_iff_mem f up hb]
  constructor
  · intro h
    exact Set.Subset.antisymm (fun _ ht => csInf_le hb ht) fun _ ht => up _ _ ht h
  intro h
  exact h.ge (mem_Ici.mpr le_rfl)

theorem classify_unattained_iff (up : Upward f) (hb : BddBelow (ray f)) :
    classify f = .unattained ↔ ray f = Ioi (sInf (ray f)) := by
  rw [classify_unattained_iff_notMem f up hb]
  constructor
  · rintro ⟨hn,hm⟩
    refine Set.Subset.antisymm ?_ (fun _ ht => above_inf f up hn ht)
    intro t ht
    exact lt_of_le_of_ne (csInf_le hb ht) (fun e => hm (e.symm ▸ ht))
  intro h
  constructor
  · obtain ⟨a,ha⟩ := exists_gt (sInf (ray f))
    exact ⟨a,h.symm ▸ (show a ∈ Ioi (sInf (ray f)) from ha)⟩
  intro hm
  exact lt_irrefl _ (mem_Ioi.mp (h.le hm))

theorem ray_boundary (up : Upward f) (hb : BddBelow (ray f)) (hne : (ray f).Nonempty) :
    ray (boundary f) = {sInf (ray f)} := by
  ext t
  rw [boundary_iff f up hb,mem_singleton_iff,and_iff_right hne]

assert_kernel_only validThreshold_iff
assert_kernel_only classify_attained_iff_mem
assert_kernel_only classify_unattained_iff_notMem
assert_kernel_only classify_attained_iff
assert_kernel_only classify_unattained_iff
assert_kernel_only ray_boundary

end TetraStereo.Combinatorics.Universal.Cell
