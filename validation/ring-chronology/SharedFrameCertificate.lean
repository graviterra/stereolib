import SharedFrameSeparation

/-! Completeness of the executable copy-agreement certificate for two shared plans
on the same indexed face and donor, with permutations of four distinct neighbours. -/
namespace SharedFrameCertificate
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary RingMonoalkeneCopyAudit
open LocalizedGenericMarkedRecalculation SharedFrameSeparation

structure Compatible (l r : SharedHandFrame) : Prop where
  rays : l.rays = r.rays
  donor : l.donor = r.donor
  four : l.firstOrder.length = 4
  distinct : l.firstOrder.Nodup
  second : l.firstOrder.Perm l.secondOrder
  otherFirst : l.firstOrder.Perm r.firstOrder
  otherSecond : l.firstOrder.Perm r.secondOrder

def pair (l r : SharedHandFrame) : Plans := ⟨some (.shared l),some (.shared r)⟩

private theorem checked_iff {l r} (h : Compatible l r) :
    (pair l r).shared?.isSome ↔ signature l.firstOrder l = signature l.firstOrder r := by
  unfold pair Plans.shared?
  simp [h.rays,h.donor,h.four,h.distinct,h.second,h.otherFirst,h.otherSecond]

/-- One coordinate map per indexed alkene face distinguishes every pair of physically
compatible shared plans that this check rejects, for every donor in that face's comparisons. -/
theorem one_measurement (f : RingAlkeneAuxiliary.Frame) (valid : Proper f) :
    ∀ l r : SharedHandFrame, l.rays = f → Compatible l r →
      ((pair l r).shared?.isSome ↔ l.outcome? (probe f) = r.outcome? (probe f)) := by
  let g := probe f
  obtain ⟨face,donors⟩ := probe_reads f valid
  intro l r hl h
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp face
  obtain ⟨hand,measured⟩ := Option.isSome_iff_exists.mp (donors l.firstOrder h.four h.distinct)
  rw [checked_iff h]
  exact (shared_outcome_eq_iff l r g l.firstOrder h.four h.distinct (.refl _) h.second h.otherFirst
    h.otherSecond (congrArg (fun rays : RingAlkeneAuxiliary.Frame => rays.measure g) h.rays) measured
    (by rw [← h.rays,hl]; exact hv)).symm

/-- The executable certificate accepts exactly universal geometric agreement, including
partial coordinate maps and degenerate measurements. -/
theorem complete {l r : SharedHandFrame} (proper : Proper l.rays) (h : Compatible l r) :
    (pair l r).shared?.isSome ↔ ∀ g : Geometry, l.outcome? g = r.outcome? g := by
  constructor
  · intro accepted g
    obtain ⟨f,_⟩ := Option.isSome_iff_exists.mp accepted
    have eq := f.property g
    change (l.outcome? g,r.outcome? g) = (f.val.outcome? g,f.val.outcome? g) at eq
    exact (congrArg Prod.fst eq).trans (congrArg Prod.snd eq).symm
  · intro all
    exact (one_measurement l.rays proper l r rfl h).mpr (all _)

end SharedFrameCertificate
assert_kernel_only SharedFrameCertificate.one_measurement
assert_kernel_only SharedFrameCertificate.complete
