import DicationPriorityCertificate

namespace DicationPriorityBoundary
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule OpeningPriorityCertificate RingRationalLigand
open private incidentAt? source forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private ranked? from OpeningPriorityCertificate
open private views? read? from DicationPriorityCertificate

private def sample (once : Bool) := read? 0 false false once ⟨2,by decide⟩
private def first (once : Bool) := if once then 8 else 6

/-- Evaluate the same observations using the existing integer nuclear labels.
This avoids constructing rational intermediate values during kernel reduction. -/
private def atomic? (v : View) (d : Nat) := do
  let ss ← incidentAt? v.donor.history.reverse.tail none v.tree
  let key := fun t => RingAlkeneLocality.atomicLayers v.mol (min d v.budget) (forwardTree t)
  let cmp := compareSparseCanonicalLayers compareCIPAtomicLabel
  let [a,b,c,h] := sortDescBy (fun a b => cmp (key a) (key b) != Ordering.lt) ss | none
  guard (cmp (key a) (key b) == Ordering.gt && cmp (key b) (key c) == Ordering.gt &&
    cmp (key c) (key h) == Ordering.gt)
  return [(source a).atom,(source b).atom,(source c).atom,(source h).atom]

private theorem atomic_eq (v : View) (d : Nat) : v.atDepth? (d+1) = atomic? v d := by
  unfold View.atDepth? atomic?
  cases found : incidentAt? _ _ _ with
  | none => rfl
  | some ss =>
    simp only [bind,Option.bind_some,ranked?,nuclear_key,compare_projection]
    let key := fun t => RingAlkeneLocality.atomicLayers v.mol (min d v.budget) (forwardTree t)
    generalize sortDescBy (fun a b => compareSparseCanonicalLayers compareCIPAtomicLabel (key a) (key b) != Ordering.lt) ss = xs
    rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨h,_|⟨e,es⟩⟩⟩⟩⟩ <;> rfl

private def fast (once : Bool) (d : Nat) := do
  let (v,w,f) ← views? 0 false false once ⟨2,by decide⟩
  compareOrders? v w f (atomic? v d) (atomic? w d)

private theorem sample_eq (once : Bool) (d : Nat) : sample once (d+1) = fast once d := by
  simp only [sample,read?,fast,certificate?,atomic_eq]

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
private theorem kept_before : fast false 4 = none := by decide +kernel
private theorem kept_at : fast false 5 = some true := by decide +kernel
private theorem omitted_before : fast true 6 = none := by decide +kernel
private theorem omitted_at : fast true 7 = some false := by decide +kernel

private theorem boundary (once : Bool) :
    sample once (first once - 1) = none ∧ sample once (first once) = some (!once) := by
  cases once
  · exact ⟨(sample_eq false 4).trans kept_before,(sample_eq false 5).trans kept_at⟩
  · exact ⟨(sample_eq true 6).trans omitted_before,(sample_eq true 7).trans omitted_at⟩

/-- On the direct-F ten-membered dication and the donor-adjacent internal
cut of the opposite arm, every horizon is classified. -/
theorem every_depth (once : Bool) (h : Nat) :
    sample once h = if first once ≤ h then some (!once) else none := by
  obtain ⟨tie,strict⟩ := boundary once
  unfold sample read? at *
  cases e : views? 0 false false once ⟨2,by decide⟩ with
  | none => rw [e] at strict; contradiction
  | some p =>
    obtain ⟨v,w,f⟩ := p
    simp only [e,bind,Option.bind_some] at *
    have pos : 0 < first once := by cases once <;> decide
    have next : first once - 1 + 1 = first once := by omega
    have exactRead := threshold tie (by simpa only [next] using strict : certificate? v w f (first once - 1 + 1) = some (!once)) h
    simpa only [show (first once - 1 < h) ↔ first once ≤ h by omega] using exactRead

end DicationPriorityBoundary
assert_kernel_only DicationPriorityBoundary.every_depth
