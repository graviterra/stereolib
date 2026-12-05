import RingRawFirstDifference

/-! Six constitutional comparisons from raw occurrence trees certify the
existing cyclic alkene report under each of its history and pi-copy choices. -/
namespace RingRawClosureAudit
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule OccurrenceNuclearKey
open RingAlkeneSphereAudit RingRawFirstDifference RingAlkeneConfiguration RingEndocyclicClosure RingRationalLigand
open BlueBookP93.Cyclic (DoubleBondDescriptorPolicy MonocyclicDoubleBondPolicy)
open LocalizedGenericMarkedRecalculation (Geometry)
open private senior? from TetraStereo.Engine.RingEndocyclicClosure
open private firstSenior? rootedReading? measure from TetraStereo.Engine.RingAlkeneConfiguration
open private project instTransCmpTableCompareTable from TetraStereo.Engine.RingRationalLigand
attribute [local instance] instTransCmpTableCompareTable

private theorem signKeys (x y : CanonicalBranchKey) :
    rule1a x y = (scan (project x) (project y)).sign := by
  unfold rule1a
  rw [← compare_projection]
  exact full _ _

private theorem reverseKeys (x y : CanonicalBranchKey) : rule1a y x = (rule1a x y).swap := by
  unfold rule1a
  rw [← compare_projection,← compare_projection]
  exact Std.OrientedCmp.eq_swap (cmp := compareTable)

private theorem senior_eq {m} (h : List Nat) (a b : Nat) :
    (senior? m h a b).map Subtype.val = (raw? m h a b).bind strict? := by
  unfold raw?
  rw [arm_eq m,arm_eq m]
  cases hx : armKey? m h a with
  | none => simp [senior?,hx]
  | some x =>
    cases hy : armKey? m h b with
    | none => simp [senior?,hx,hy]
    | some y =>
      have ax := Option.attach_eq_some _ ⟨x,hx⟩
      have ay := Option.attach_eq_some _ ⟨y,hy⟩
      have signed := signKeys x y
      cases hs : scan (project x) (project y) with
      | tied =>
        have xy : rule1a x y = .eq := signed.trans (hs ▸ rfl)
        simp [senior?,ax,ay,reverseKeys x y,xy,hs,strict?]
      | first k left =>
        cases left <;> simp [hs,Decision.sign] at signed <;> simp [senior?,ax,ay,hs,strict?,reverseKeys x y,signed]

private theorem first_eq {m} (p a b : Nat) :
    firstSenior? m p a b = (raw? m [p] a b).bind strict? := by
  unfold raw?
  rw [arm_eq m,arm_eq m]
  cases hx : armKey? m [p] a <;> cases hy : armKey? m [p] b <;>
    simp [firstSenior?,hx,hy,signKeys]
  rename_i x y
  cases eq : scan (project x) (project y) with
  | tied => rfl
  | first k left => cases left <;> rfl

private theorem end_eq {m} (p q : Nat) :
    (RingEndocyclicClosure.order? m p q).map Subtype.val = (endTrace? m p q).bind EndTrace.order? := by
  unfold endTrace?
  split <;> rename_i h
  · rename_i a b
    simp only [Option.bind_some,EndTrace.order?]
    rw [← senior_eq,← senior_eq]
    unfold RingEndocyclicClosure.order?
    dsimp only
    split
    next a' b' eq =>
      obtain ⟨rfl,rfl⟩ : a = a' ∧ b = b' := by simpa using h.symm.trans eq
      cases senior? m [p] a b <;> cases senior? m [q,p] a b <;> rfl
    next bad => exact False.elim (bad _ _ h)
  · unfold RingEndocyclicClosure.order?
    dsimp only
    split
    next a b eq => exact False.elim (h a b eq)
    next => rfl

private theorem measure_eq {m} (p q : Nat) (f : RingAlkeneConfiguration.Frame) (policy)
    (g : Geometry) :
    measure m g p q f policy = (make m p q f policy).report g p q := by
  have l := end_eq (m := m) p q
  have r := end_eq (m := m) q p
  have ranks : ranks? m p q f = (make m p q f policy).rankings? := by
    unfold ranks? Audit.rankings? make
    dsimp only
    rw [← l,← r]
    cases RingEndocyclicClosure.order? m p q <;> cases RingEndocyclicClosure.order? m q p <;> rfl
  unfold Audit.report
  rw [show measure m g p q f policy = (⟨f,policy,
    (f.cis? g p q).map (fun c => if c then .cis else .trans),
    (f.cis? g p q).bind (fun c => (ranks? m p q f).map (fun v => v.readings c)),
    (f.cis? g p q).bind (noAxisDuplicate? m p q f)⟩ : Report) from rfl]
  dsimp only [make] at ranks ⊢
  rw [ranks]
  congr 1
  cases h : f.cis? g p q with
  | none => rfl
  | some c =>
    simp only [bind,Option.bind_some,noAxisDuplicate?,rootedReading?,first_eq]

/-- Exact equality for all raw graphs, axes and coordinate tables. The
constitutional scanner preserves fractional labels, missing keys and ties. -/
theorem raw_exact (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :
    RingAlkeneSphereAudit.fromRaw? m g i j = RingAlkeneConfiguration.fromRaw? m g i j := by
  by_cases size : g.positions.length = m.atomCount
  · by_cases sup : supported m
    · cases hf : frame? m (min i j) (max i j) with
      | none => simp [RingAlkeneSphereAudit.fromRaw?,audit?,RingAlkeneConfiguration.fromRaw?,size,sup,hf]
      | some f =>
        cases hp : MonocyclicDoubleBondPolicy f.val.path.length (f.val.doubleCount m) <;>
          simp [RingAlkeneSphereAudit.fromRaw?,audit?,RingAlkeneConfiguration.fromRaw?,size,sup,hf,hp,measure_eq]
    · simp [RingAlkeneSphereAudit.fromRaw?,audit?,RingAlkeneConfiguration.fromRaw?,size,sup]
  · simp [RingAlkeneSphereAudit.fromRaw?,RingAlkeneConfiguration.fromRaw?,size]

theorem all_geometries {m i j a} (ok : audit? m i j = some a) (g : SpatialConfiguration) :
    RingAlkeneConfiguration.fromRaw? m g i j =
      if g.positions.length = m.atomCount then some (a.report (fun z => g.positions[z]?) (min i j) (max i j)) else none := by
  rw [← raw_exact]
  by_cases size : g.positions.length = m.atomCount <;> simp [RingAlkeneSphereAudit.fromRaw?,size,ok]

end RingRawClosureAudit
assert_kernel_only RingRawClosureAudit.all_geometries
assert_kernel_only RingRawClosureAudit.raw_exact
