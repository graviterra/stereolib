import TetraStereo.Engine.RingCyclicOxime
import TetraStereo.Engine.RingOccurrenceHandParity

/-! Determine the relation between the two descriptors from the four raw
priority orders, before measuring any spatial coordinates. -/
namespace CyclicOximeCorrelation
open TetraStereo.OneCenter TetraStereo.Engine RingCyclicOxime RingAlkeneAuxiliary
open RawMolecule LocalizedGenericMarkedRecalculation
open private relative_readback from TetraStereo.Engine.RingOccurrenceHandParity
open private source from TetraStereo.Engine.RingAlkeneAuxiliary
open private atomOrder? compile? from TetraStereo.Engine.RingCyclicOxime

/-- All four rankings name the same four distinct physical rays. -/
structure Physical (m : RawMolecule) (f : RingCyclicOxime.Frame) : Prop where
  four : (m.writtenNeighbors f.center).length = 4
  distinct : (m.writtenNeighbors f.center).Nodup
  first : f.orders.firstAux.Perm (m.writtenNeighbors f.center)
  second : f.orders.secondAux.Perm (m.writtenNeighbors f.center)
  besideFirst : f.orders.besideFirst.Perm (m.writtenNeighbors f.center)
  besideSecond : f.orders.besideSecond.Perm (m.writtenNeighbors f.center)

private theorem mapped_ids {α β γ : Type} {xs : List α} {ys : List β}
    {read : α → Option β} {key : α → γ} {id : β → γ}
    (hit : xs.mapM read = some ys) (same : ∀ x y, read x = some y → id y = key x) :
    ys.map id = xs.map key := by
  have aligned := CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ hit
  clear hit
  induction aligned with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons (same _ _ h) ih

private theorem aux_physical {m root path center core ids}
    (hit : invariantDonorOrder? m root (path ++ [center]) core = some ids) :
    (m.writtenNeighbors center).length = 4 ∧ (m.writtenNeighbors center).Nodup ∧
    ids.Perm (m.writtenNeighbors center) := by
  obtain ⟨tree,_,policies⟩ := (invariantDonorOrder_iff ..).mp hit
  obtain ⟨rays,row,seen,perm,_,rfl⟩ := projectedDonorOrder_sound (policies [] (List.nil_sublist _))
  unfold donorRays? at seen
  obtain ⟨_,good,rest⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨sides,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,heads,entries⟩ := Option.bind_eq_some_iff.mp rest
  simp only [List.getLast?_append_cons,List.getLast?_singleton,Option.getD_some] at good heads
  have hg : (m.writtenNeighbors center).length = 4 ∧
      RingSilentPair.Neighbors m center (m.writtenNeighbors center) := by
    unfold guard at good
    split at good <;> simp_all
  have hs : (sides.map (fun t => (source t).atom)).Perm (m.writtenNeighbors center) := by
    unfold guard at heads
    split at heads <;> simp_all
  refine ⟨hg.1,hg.2.1,(perm.map DonorRay.atom).trans ?_⟩
  rw [mapped_ids entries (key := fun t => (source t).atom) (id := DonorRay.atom) (by
    intro t r got
    obtain ⟨key,_,out⟩ := Option.bind_eq_some_iff.mp got
    cases out
    rfl)]
  exact hs

private theorem atom_physical {m f win ids} (hit : atomOrder? m f win = some ids) :
    ids.Perm (m.writtenNeighbors f.center) := by
  unfold atomOrder? at hit
  obtain ⟨keyed,keys,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨row,picked,out⟩ := Option.bind_eq_some_iff.mp rest
  cases out
  have hp := (List.mem_permutations'.mp (List.mem_of_find?_eq_some picked)).map Prod.fst
  have ids := mapped_ids keys (key := id) (id := Prod.fst) (by
    intro x y got
    obtain ⟨key,_,out⟩ := Option.bind_eq_some_iff.mp got
    cases out
    rfl)
  simpa [ids] using hp

private theorem compiled_physical {m p n f} (hit : compile? m p n = some f) : Physical m f := by
  unfold compile? at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨face,k⟩,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨a,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨b,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨first,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨second,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨u,hu,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,hv,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨x,hx,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨y,hy,out⟩ := Option.bind_eq_some_iff.mp hit
  cases out
  exact ⟨(aux_physical hu).1,(aux_physical hu).2.1,(aux_physical hu).2.2,
    (aux_physical hv).2.2,atom_physical hx,atom_physical hy⟩

theorem raw_physical {m i j f} (hit : frame? m i j = some f) : Physical m f := by
  unfold frame? at hit
  split at hit <;> exact compiled_physical hit

/-- The relation is independent of the oxygen face precisely when the two
final atom rankings have opposite permutation parity. -/
theorem face_independent {o c} (ok : coupling? o = some c) :
    c.besideFirst = c.besideSecond ↔
      permutationIsEven o.besideFirst ≠ permutationIsEven o.besideSecond := by
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp ok
  cases out
  cases permutationIsEven o.firstAux <;> cases permutationIsEven o.besideFirst <;>
    cases permutationIsEven o.besideSecond <;> decide

private theorem parity_hand {m g xs ys x y} (perm : xs.Perm ys) (four : xs.length = 4)
    (nd : xs.Nodup) (hx : RingDonorGeometry.stableHand? m g 0 xs = some x)
    (hy : RingDonorGeometry.stableHand? m g 0 ys = some y) :
    (x = y ↔ permutationIsEven xs = permutationIsEven ys) := by
  have read := relative_readback g perm four nd
  rw [(RingDonorGeometry.stableHand_iff.mp hx).2.1,(RingDonorGeometry.stableHand_iff.mp hy).2.1] at read
  by_cases h : permutationIsEven xs = permutationIsEven ys <;>
    cases x <;> cases y <;> simp [h,RS.swap] at read ⊢

theorem assigned {m f g face bond atom} (phys : Physical m f)
    (hit : f.orders.assign? m g face = some (bond,atom)) :
    ∃ c, coupling? f.orders = some c ∧
      ((bond = .seqCis ↔ atom = .R) ↔ (if face then c.besideFirst else c.besideSecond) = true) := by
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨z,hz,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨s,hs,out⟩ := Option.bind_eq_some_iff.mp rest
  cases out
  have four := phys.first.length_eq.trans phys.four
  have nd := phys.first.nodup_iff.mpr phys.distinct
  have ab := parity_hand (phys.first.trans phys.second.symm) four nd ha hb
  have different : a ≠ b := by rintro rfl; simp [bondLabel?] at hz
  have odd := ab.not.mp different
  refine ⟨⟨permutationIsEven f.orders.firstAux == permutationIsEven f.orders.besideFirst,
    permutationIsEven f.orders.firstAux != permutationIsEven f.orders.besideSecond⟩,
    by simp [coupling?,odd,guard],?_⟩
  cases face <;> simp only [Bool.false_eq_true,if_true,if_false] at hs ⊢
  · have rel := parity_hand (phys.first.trans phys.besideSecond.symm) four nd ha hs
    cases a <;> cases b <;> cases bond <;> cases atom <;> simp [bondLabel?,guard] at hz rel ⊢ <;> tauto
  · have rel := parity_hand (phys.first.trans phys.besideFirst.symm) four nd ha hs
    cases a <;> cases b <;> cases bond <;> cases atom <;> simp [bondLabel?,guard] at hz rel ⊢ <;> tauto

open private side? pairing? from TetraStereo.Engine.RingMonoalkeneReport

/-- This is the measured OH face of the imine used by the raw reader. -/
def face? (f : RingCyclicOxime.Frame) (cfg : SpatialConfiguration) : Option Bool := do
  let side := side? (fun i => cfg.positions[i]?) f.carbon f.nitrogen
  let x ← side f.first f.oxygen
  let y ← side f.second f.oxygen
  pairing? x (-x) y (-y)

/-- Every successful raw report obeys the constitution-only two-face
prediction. The caller supplies neither ranked rays nor hand observations. -/
theorem raw_report {m cfg i j report}
    (ok : RingCyclicOxime.fromRaw? m cfg i j = some report) :
    ∃ f face c, frame? m i j = some f ∧ face? f cfg = some face ∧
      rawCoupling? m i j = some c ∧
      ((report.bond = .seqCis ↔ report.atom = .R) ↔
        (if face then c.besideFirst else c.besideSecond) = true) := by
  obtain ⟨f,hf,read⟩ := Option.bind_eq_some_iff.mp ok
  unfold RingCyclicOxime.Frame.read? at read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨x,hx,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨y,hy,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨face,hface,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨bond,atom⟩,order,out⟩ := Option.bind_eq_some_iff.mp read
  cases out
  obtain ⟨c,hc,law⟩ := assigned (raw_physical hf) order
  exact ⟨f,face,c,hf,Option.bind_eq_some_iff.mpr ⟨_,hx,Option.bind_eq_some_iff.mpr ⟨_,hy,hface⟩⟩,
    Option.bind_eq_some_iff.mpr ⟨_,hf,hc⟩,law⟩

/-- A single graph calculation suffices to predict the descriptor relation
for every spatial configuration on which the public reader assigns. -/
theorem all_geometries {m i j same}
    (prediction : rawCoupling? m i j = some ⟨same,same⟩) {cfg report}
    (ok : RingCyclicOxime.fromRaw? m cfg i j = some report) :
    (report.bond = .seqCis ↔ report.atom = .R) ↔ same = true := by
  obtain ⟨_,face,c,_,_,measured,law⟩ := raw_report ok
  rw [prediction] at measured
  cases measured
  cases face <;> exact law

/-- Equal auxiliary parity precludes a paired report at every geometry. -/
theorem no_coupling {m i j} (absent : rawCoupling? m i j = none) (cfg) :
    RingCyclicOxime.fromRaw? m cfg i j = none := by
  cases h : RingCyclicOxime.fromRaw? m cfg i j with
  | none => rfl
  | some r =>
    obtain ⟨_,_,_,_,_,pred,_⟩ := raw_report h
    rw [absent] at pred
    contradiction

end CyclicOximeCorrelation
assert_kernel_only CyclicOximeCorrelation.raw_physical
assert_kernel_only CyclicOximeCorrelation.face_independent
assert_kernel_only CyclicOximeCorrelation.assigned
assert_kernel_only CyclicOximeCorrelation.raw_report
assert_kernel_only CyclicOximeCorrelation.all_geometries
assert_kernel_only CyclicOximeCorrelation.no_coupling
