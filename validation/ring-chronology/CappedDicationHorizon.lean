import CappedDicationOrder

/-! Exact number of addressed nuclear-charge spheres required to distinguish
the two leading physical donor neighbours in every opened dication. -/
namespace CappedDicationHorizon
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule PartnerDonorBranches
open CappedDicationGraph OpeningPriorityCertificate MethyleneOpening RingRationalLigand
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private fork_ray from CappedDicationOrder
open private forks fork3 fork2 from MethyleneOpening
open private strict_take from TetraStereo.Engine.RingCoreDistance
open private instTransCmpTableCompareTable from TetraStereo.Engine.RingRationalLigand
attribute [local instance] instTransCmpTableCompareTable

/-- With sphere one at the attachment atom, the first strict comparison
of the leading pair occurs at sphere n+6, irrespective of the opening. -/
theorem first_difference (n : Nat) (high right : Bool) (j : Fin (n+3)) :
    let m := opened n high right j
    ∃ t a b, RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 2) = some t ∧
      a ∈ children t ∧ b ∈ children t ∧ (source a).atom = incoming n right ∧ (source b).atom = tether n ∧
      ∀ d, let key := fun u => nuclear m d (forwardTree u)
           (d+1 < n+6 → key a = key b) ∧ (n+6 ≤ d+1 → compareTable (key a) (key b) = .gt) := by
  intro m
  obtain ⟨t,built,a,am,aid,x,pa,ax⟩ := fork_ray n high right true j
  obtain ⟨s,bs,b,bm,bid,y,pb,by'⟩ := fork_ray n high right false j
  obtain rfl := Option.some.inj (built.symm.trans bs)
  refine ⟨t,a,b,built,am,bm,aid,bid,?_⟩
  let k := n+4
  let A := fun f => nuclear m f (forwardTree a)
  let B := fun f => nuclear m f (forwardTree b)
  change nuclear m 1 x = fork3 at ax
  change nuclear m 1 y = fork2 at by'
  have sameHead : nuclear m 0 x = nuclear m 0 y := by
    rw [← nuclear_prefix m (d := 0) (f := 1) (by decide) x,
      ← nuclear_prefix m (d := 0) (f := 1) (by decide) y,ax,by']
    rfl
  have early : A k = B k := by
    have la := peel_rows pa 0
    have lb := peel_rows pb 0
    simp only [Nat.zero_add] at la lb
    exact la.trans ((congrArg (PartnerCorridorOrders.extend k) sameHead).trans lb.symm)
  have later : compareTable (A (k+1)) (B (k+1)) = .gt := by
    have la := peel_rows pa 1
    have lb := peel_rows pb 1
    rw [ax,Nat.add_comm 1] at la
    rw [by',Nat.add_comm 1] at lb
    change compareTable (nuclear m (n+4+1) _) (nuclear m (n+4+1) _) = _
    rw [la,lb]
    exact (PartnerCorridorOrders.transfer (forks (x := fork3) (y := fork2) rfl rfl) k).full
  intro d
  dsimp only
  constructor
  · intro small
    have le : d ≤ k := by dsimp [k]; omega
    exact (nuclear_prefix m le (forwardTree a)).symm.trans
      ((congrArg (List.take (d+1)) early).trans (nuclear_prefix m le (forwardTree b)))
  · intro large
    have le : k+1 ≤ d := by dsimp [k]; omega
    have cut : compareTable ((A d).take (k+1+1)) ((B d).take (k+1+1)) = .gt := by
      simpa only [A,B,nuclear_prefix m le] using later
    exact (strict_take _ (k+1+1) (A d) (B d) (by
      rw [show ((A d).take _).compareLex _ ((B d).take _) = .gt from cut]; decide)).trans cut

end CappedDicationHorizon
assert_kernel_only CappedDicationHorizon.first_difference
