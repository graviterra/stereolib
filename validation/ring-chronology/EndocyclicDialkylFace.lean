import EndocyclicDialkylOrder

/-! Connect the local dialkyl formula at both ends to a geometric E/Z
reading from the complete production keys. -/
namespace EndocyclicDialkylFace
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand RingEndocyclicCoreCut
open EndocyclicOppositeAlkyl EndocyclicDialkylOrder EndocyclicAlkylTree OccurrenceNuclearKey
open RingAlkeneConfiguration MethyleneOpening OpeningPriorityCertificate
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private firstSenior? rootedReading? from TetraStereo.Engine.RingAlkeneConfiguration
open private degree nextRow from EndocyclicAlkylTree
open private stack from TetraStereo.Engine.RingRationalLigand
open private carbon from MethyleneOpening
open private project from TetraStereo.Engine.RingRationalLigand

/-- The far observation used below follows from the actual return edge,
the exterior single bond and saturation of its real child. -/
theorem exterior_shell {m : RawMolecule} (ad : m.Admissible) {t : CanonicalSourceTree} {root side par gen}
    (built : RingCoreCopies.occurrenceTree? m gen (source t) = some t)
    (inc : source t ∈ m.canonicalChildren par) (live : (source t).provenance = .realAtom)
    (z : m.atomZAt (source t).atom = 6) (rootZ : m.atomZAt root = 6)
    (val : m.incidentBondOrderSum (source t).atom ≤ 4)
    (axis : m.bondOrder (source t).atom root = 2) (single : m.bondOrder (source t).atom side = 1)
    (nr : root ≠ (source t).atom) (pr : root ≠ (source t).parent) (seen : root ∈ (source t).history)
    (ns : side ≠ (source t).atom) (ps : side ≠ (source t).parent) (unseen : side ∉ (source t).history)
    (deep : 2 < (source t).history.length)
    (saturated : ∀ w ∈ children t, (source w).atom = side → (source w).provenance = .realAtom →
      Alkyl m (forwardTree w)) :
    ∃ (w : CanonicalSourceTree) (a : Alkyl m (forwardTree w)), w ∈ children t ∧
      (source w).atom = side ∧ nuclear m 2 (forwardTree t) = returning (degree a) := by
  obtain ⟨w,mem,id,real,rows⟩ := return_fork ad built inc live z rootZ val axis single nr pr seen ns ps unseen deep
  let a := saturated w mem id real
  refine ⟨w,a,mem,id,?_⟩
  exact (rows 1).trans (by rw [nextRow a]; rfl)

/-- The two exterior paths are identified on the engine's actual
occurrence tree. No successful key construction or comparison is an input. -/
structure End (m : RawMolecule) (root ring arm : Nat) where
  tree : CanonicalSourceTree
  ringChild : CanonicalSourceTree
  armChild : CanonicalSourceTree
  inside : root < m.atomCount
  built : RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot root) = some tree
  ringMem : ringChild ∈ children tree
  armMem : armChild ∈ children tree
  ringLive : (source ringChild).forcedLeaf = false
  armLive : (source armChild).forcedLeaf = false
  ringId : (source ringChild).atom = ring
  armId : (source armChild).atom = arm
  ringSpacers : Nat
  oppositeDegree : Fin 4
  tip : Tree
  route : peel? m ringSpacers (forwardTree ringChild) = some tip
  far : nuclear m 2 tip = returning oppositeDegree
  pendant : Alkyl m (forwardTree armChild)

def End.predicted {m root ring arm} (s : End m root ring arm) :=
  let arm := inspect s.pendant
  orderAt s.oppositeDegree arm.kind s.ringSpacers arm.spacers (m.atomCount+1)

theorem End.keys {m root ring arm} (s : End m root ring arm) (ordinary : Ordinary m) :
    ∃ x y, RingEndocyclicClosure.armKey? m [root] ring = some x ∧
      RingEndocyclicClosure.armKey? m [root] arm = some y ∧
      RingEndocyclicClosure.rule1a x y = s.predicted := by
  obtain ⟨x,hx,px⟩ := EndocyclicFreshKeys.real_arm ordinary s.inside s.built s.ringMem s.ringLive
  obtain ⟨y,hy,py⟩ := EndocyclicFreshKeys.real_arm ordinary s.inside s.built s.armMem s.armLive
  refine ⟨x,y,s.ringId ▸ hx,s.armId ▸ hy,?_⟩
  unfold RingEndocyclicClosure.rule1a
  rw [← compare_projection]
  change compareTable (project x) (project y) = _
  rw [px,py]
  exact classified s.route s.far s.pendant (m.atomCount+1)

private def ringFirst : Ordering → Option Bool
  | .gt => some true | .lt => some false | .eq => none

private theorem End.selects {m root ring arm} (s : End m root ring arm) (ordinary : Ordinary m) :
    firstSenior? m root ring arm = ringFirst s.predicted := by
  obtain ⟨x,y,hx,hy,cmp⟩ := s.keys ordinary
  unfold firstSenior?
  simp only [hx,hy,Option.bind_some,bind,cmp]
  cases s.predicted <;> rfl

/-- After both ends are classified, every geometry of the supported
ordered frame factors through its measured face and the two predicted signs. -/
theorem geometry {m : RawMolecule} {p q} {f : RingAlkeneConfiguration.Frame} (pq : p ≤ q) (ordinary : Ordinary m)
    (supported : supported m = true) (found : (frame? m p q).map Subtype.val = some f)
    (left : End m p f.leftRing f.leftOther) (right : End m q f.rightRing f.rightOther)
    (g : SpatialConfiguration) (size : g.positions.length = m.atomCount) :
    endpointRootedBond? m g p q = (do
      let cis ← f.cis? (fun i => g.positions[i]?) p q
      let a ← ringFirst left.predicted
      let b ← ringFirst right.predicted
      return RingEndocyclicClosure.descriptor cis a b) := by
  obtain ⟨f',hf,eq⟩ := Option.map_eq_some_iff.mp found
  have guardOK : (guard (RingAlkeneConfiguration.supported m && g.positions.length == m.atomCount) : Option Unit) = some () := by
    simp [guard,supported,size]
  unfold endpointRootedBond?
  dsimp only
  rw [guardOK,Nat.min_eq_left pq,Nat.max_eq_right pq,hf]
  change ((f'.val.cis? (fun i => g.positions[i]?) p q).bind (rootedReading? m p q f'.val)) = _
  rw [eq]
  cases h : f.cis? (fun i => g.positions[i]?) p q with
  | none => rfl
  | some c =>
    simp only [Option.bind_some,bind,rootedReading?,left.selects ordinary,right.selects ordinary]

end EndocyclicDialkylFace
assert_kernel_only EndocyclicDialkylFace.geometry
