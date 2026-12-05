import PartnerNuclearLayers
import PartnerProjectedPaths

/-! Physical labels on every reoriented component in the shared-donor ring family. -/
namespace PartnerNuclearCuts
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid
open PartnerNuclearLayers PartnerRingTopology
open private source children cut comparisonRoot? forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private Fits fits_step zero_impossible root_fits projected_member readSide from PartnerComponentTotal
open private Valid layout valid_root from PartnerProjectedPaths

private theorem labels_of_valid {m : RawMolecule} (isolated : m.localizedMancudeEdges = [])
    {t h} (size : Fits h t) (valid : Valid m t)
    (physical : ∀ d, (source t).provenance ≠ .phantom d) : Nuclear m t := by
  induction h generalizing t with
  | zero => exact (zero_impossible _ size).elim
  | succ h ih =>
    obtain ⟨p,cs⟩ := t
    constructor
    · change ∀ d, p.provenance ≠ .phantom d at physical
      cases tag : p.provenance <;>
        simp [canonicalRule1aLabelAuthoritative?,mancudeRule1aLabelAuthoritative?,tag,isolated,
          containsUndirectedEdge,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator]
      exact (physical _ tag).elim
    · intro u hu
      have row := layout valid
      apply ih (((fits_step _ _).mp size).2 u hu) (row.2 u hu)
      exact m.canonicalChildren_provenance_ne_phantom _ _ (row.1.mem_iff.mp (List.mem_map_of_mem hu))

private theorem projected {m t} (core policy) (labels : Nuclear m t) :
    Nuclear m (RingCoreCopies.project core policy t) := by
  induction labels with
  | @node p cs head kids ih =>
    constructor
    · exact head
    · intro u hu
      obtain ⟨v,hv,rfl|rfl⟩ := projected_member core policy p cs u hu
      · exact kids _ hv
      · exact ih v hv

private theorem sides {m : RawMolecule} {c dst : Cursor} (route : Reach c dst)
    (tree : Nuclear m c.tree) (back : ∀ t ∈ c.back, Nuclear m t) :
    ∀ s ∈ dst.sides, Nuclear m s := by
  induction route with
  | @here c =>
    obtain ⟨⟨p,cs⟩,b⟩ := c
    intro s mem
    rcases List.mem_append.mp mem with prev|child
    · exact back _ (by simpa using prev)
    · cases tree with
      | node _ kids => exact kids _ child
  | @step u dst c mem _ ih =>
    obtain ⟨t,b⟩ := c
    obtain ⟨p,cs⟩ := t
    obtain ⟨head,kids⟩ := tree
    apply ih (kids _ mem)
    intro t ht
    change t ∈ some (cut _ u b) at ht
    obtain rfl : cut _ u b = t := by simpa using ht
    constructor
    · exact head
    · intro v hv
      rw [CanonicalSourceForest.toList_ofList] at hv
      rcases List.mem_append.mp hv with prev|sib
      · exact back _ (by simpa using prev)
      · exact kids _ (List.mem_of_mem_erase sib)

/-- Every incident component at every reachable occurrence has a complete key whose entire
Rule 1a table is read by the production nuclear sorter, for either scaffold and any core projection. -/
theorem all_sides (n : Nat) (once high : Bool) {root}
    (inside : root < (molecularGraph n once high).atomCount) :
    let m := molecularGraph n once high
    ∃ t, comparisonRoot? m root = some t ∧ ∀ core policy (c : Cursor),
      Reach ⟨RingCoreCopies.project core policy t,none⟩ c → ∀ s ∈ c.sides, ∀ depth back,
        ∃ k, readSide m (2*m.atomCount+3) depth back s = some k ∧
          mapCanonicalAtomicLayers (RingAlkeneLocality.atomicLayers m (2*m.atomCount+3) (forwardTree s)) =
            PartnerLocalPrefix.table k := by
  let m := molecularGraph n once high
  obtain ⟨t,read,total⟩ := PartnerComponentTotal.family_total n once high root inside
  have well := (PartnerRootTotal.admitted n once high).1
  obtain ⟨origin,valid⟩ := valid_root well inside read
  have labels := labels_of_valid (PartnerForkLabels.no_resonance_edges n once high)
    (root_fits well inside read) valid (by rw [origin]; simp [canonicalCenterRoot])
  refine ⟨t,read,?_⟩
  intro core policy c route s hs depth back
  obtain ⟨k,hk⟩ := total core policy c route s hs depth back
  exact ⟨k,hk,component_layers (sides route (projected core policy labels) (by simp) s hs) hk⟩

end PartnerNuclearCuts
assert_kernel_only PartnerNuclearCuts.all_sides
