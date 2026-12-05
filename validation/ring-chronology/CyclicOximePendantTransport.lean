import CycloalkylRelativeControl
import TetraStereo.Engine.RingOppositeDonorArms

namespace CyclicOximePendantTransport
open TetraStereo.OneCenter TetraStereo.Engine
open CertifiedLocalizedCIPInput LocalizedGenericMarkedRecalculation LocalizedMarkedTerminalGaugeSwap
open RingNestedActivePair (Labels)
open private molecule pairs near far geometry from CycloalkylRelativeControl

/-- The same molecular permutation must induce a transposition on each observed
frame. The row may use any priority ordering of its four distinct ligands. -/
def Reverses (σ : Nat ≃ Nat) (row : List Nat) : Prop :=
  row.Nodup ∧ row.length = 4 ∧ ∃ a ∈ row, ∃ b ∈ row, a ≠ b ∧
    ∀ x ∈ row, σ x = swapAtom a b x

instance {σ row} : Decidable (Reverses σ row) := by unfold Reverses; infer_instance

theorem reverses_perm {σ r s} (h : Reverses σ r) (p : s.Perm r) : Reverses σ s := by
  obtain ⟨nd,len,a,ha,b,hb,ne,act⟩ := h
  exact ⟨p.nodup_iff.mpr nd,p.length_eq.trans len,a,p.mem_iff.mpr ha,b,p.mem_iff.mpr hb,ne,
    fun x hx => act x (p.mem_iff.mp hx)⟩

theorem hand {σ row} (h : Reverses σ row) (g : Geometry) :
    readback? g (row.map σ) = (readback? g row).map RS.swap := by
  obtain ⟨nd,len,a,ha,b,hb,ne,act⟩ := h
  rw [List.map_congr_left act]
  exact readback_swapAtom g a b ne row nd len ha hb

/-- The upper observation measures one ranked frame. The relative observation
uses the distal hand to choose the order of the two near ring directions, as
in SideRing.entrySense?. The caller supplies which ordered frames a cursor uses. -/
inductive Observation where
  | upper (row : List Nat)
  | relative (nearRow farRow : List Nat)

def Observation.supported (σ : Nat ≃ Nat) : Observation → Prop
  | .upper row => Reverses σ row
  | .relative n f => Reverses σ n ∧ Reverses σ f

def Observation.rename (σ : Nat ≃ Nat) : Observation → Observation
  | .upper row => .upper (row.map σ)
  | .relative n f => .relative (n.map σ) (f.map σ)

def Observation.read? (g : Geometry) : Observation → Option Labels
  | .upper row => (readback? g row).map fun h => (.chiral h,.chiral h.swap)
  | .relative n f => do
    let a ← readback? g n
    let b ← readback? g f
    let d := LocalizedTetrahedralRSPseudoDescriptor.pseudoasymmetric
      (pseudoRSOfRS (if b == RS.R then a else a.swap))
    return (d,d)

theorem Observation.transport {σ o} (h : Observation.supported σ o) (g : Geometry) :
    (o.rename σ).read? g = (o.read? g).map RingOppositeDonorArms.flip := by
  cases o with
  | upper r =>
    simp only [rename,read?,hand h g]
    rcases readback? g r with _|⟨_|_⟩ <;> rfl
  | relative n f =>
    simp only [rename,read?,hand h.1 g,hand h.2 g]
    rcases readback? g n with _|⟨_|_⟩ <;> rcases readback? g f with _|⟨_|_⟩ <;> rfl

/-- An empty cursor publishes a known absence. Missing coordinates for a
required frame leave the publication unresolved. -/
def publish (g : Geometry) : Option Observation → Option (Option Labels)
  | none => some none
  | some o => (o.read? g).map some

/-- Matching the ranked physical rows and their roles at each occurrence is
sufficient for the native opposite-donor comparison. No descriptor equality
or Rule 4b word equality is assumed. -/
theorem opposite {i j : LocalizedChemicalRing.Input} (c : RingGeometryExchange.Carrier i j)
    (σ : Nat ≃ Nat) (g : Geometry) (left : RingActivePairs.Site i → Option Observation)
    (right : RingActivePairs.Site j → Option Observation)
    (matched : ∀ q, c.domain q → right (c.image q).occurrence = (left q.occurrence).map (·.rename σ))
    (physical : ∀ q, c.domain q → ∀ o ∈ left q.occurrence, o.supported σ) :
    RingOppositeDonorArms.Opposite c (fun s => publish g (left s)) (fun s => publish g (right s)) := by
  intro q on
  simp only [matched q on]
  cases h : left q.occurrence with
  | none => rfl
  | some o =>
    have good := physical q on o (by simp [h])
    simp only [Option.map_some,publish,Observation.transport good g]
    cases o.read? g <;> rfl

/-- Combine the main ring reflection with the pendant reflection. The first
three transpositions exchange the two main methylenes and their hydrogens. -/
private def jointPairs := [(1,3),(13,16),(14,17)] ++ pairs
private def joint := RingLigandReflection.exchange jointPairs
private def donor := [1,3,6,15]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem molecule_exchange :
    RingLigandExchange.Exchange molecule joint ∧ joint 0 = 0 ∧ joint 4 = 4 ∧ joint 1 = 3 ∧
    RingSilentPair.Neighbors molecule 2 donor ∧ RingSilentPair.Neighbors molecule 6 near ∧
    RingSilentPair.Neighbors molecule 9 far ∧
    ∀ r ∈ [donor,near,far], Reverses joint r := by
  have cert : (RingLigandReflection.certify? molecule jointPairs).isSome = true := by decide
  obtain ⟨w,_⟩ := Option.isSome_iff_exists.mp cert
  exact ⟨w.down,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

/-- The same graph exchange works for every priority ordering at each of
the three physical methines, including geometries with missing or flat rows. -/
theorem three_hands (g : Geometry) {site row} (hs : site ∈ [donor,near,far]) (p : row.Perm site) :
    readback? g (row.map joint) = (readback? g row).map RS.swap :=
  hand (reverses_perm (molecule_exchange.2.2.2.2.2.2.2 site hs) p) g

private def onMethine (row : List Nat) := ∃ site ∈ [donor,near,far], row.Perm site

private def onMolecule : Observation → Prop
  | .upper r => onMethine r
  | .relative n f => onMethine n ∧ onMethine f

private theorem methine_reverses {row} (p : onMethine row) : Reverses joint row := by
  obtain ⟨site,hs,order⟩ := p
  exact reverses_perm (molecule_exchange.2.2.2.2.2.2.2 site hs) order

private theorem molecule_supported {o} (p : onMolecule o) : o.supported joint := by
  cases o with
  | upper => exact methine_reverses p
  | relative => exact ⟨methine_reverses p.1,methine_reverses p.2⟩

/-- For the reflected pair of oxime arms, the remaining input to the native
comparison is a correspondence of ranked frames and the normal readiness
conditions. This gives an equality of the actual preferred Rule 4b keys. -/
theorem preferred_keys {i : LocalizedChemicalRing.Input} (c : RingGeometryExchange.Carrier i i)
    (g : Geometry) (obs : RingActivePairs.Site i → Option Observation)
    (matched : ∀ q, c.domain q → obs (c.image q).occurrence = (obs q.occurrence).map (·.rename joint))
    (rows : ∀ q, c.domain q → ∀ o ∈ obs q.occurrence, onMolecule o)
    {f : RingActivePairs.Site i} (rd : RingGroupedStereo.Ready f (fun s => publish g (obs s)))
    (q : RingActivePairs.Arm i) (dom : c.domain q) (vq : i.certified.LocalizedRerootCursorValid q)
    (vp : i.certified.LocalizedRerootCursorValid (c.image q)) (oq : q.occurrence.val.root = f.val.root)
    (oq' : (c.image q).occurrence.val.root = f.val.root) (rev : Bool) :
    ∃ a b : RingFullPathEligibility.Key,
      RingFullPathEligibility.key? i (fun s => publish g (obs s)) rev q = some a ∧
      RingFullPathEligibility.key? i (fun s => publish g (obs s)) rev (c.image q) = some b ∧
      a.throughFourA = b.throughFourA ∧ a.bestFourB = b.bestFourB ∧ a.fourC = b.fourC := by
  obtain ⟨a,b,ha,hb,ua,ub,lo,_⟩ := RingOppositeDonorArms.words
    (opposite c joint g obs obs matched (fun t ht o ho => molecule_supported (rows t ht o ho))) rd rd q dom vq vp oq oq' rev
  exact ⟨a,b,ha,hb,ua,ub,lo⟩

/-- Extend the previously measured pendant with coordinates for the two main
ring arms and the donor hydrogen. Only the distal methyl and hydrogen change
position between face arrangements. -/
private def fixture (face : Bool) : Geometry := fun i =>
  match i with
  | 1 => some ⟨5,1,0⟩
  | 3 => some ⟨5,-1,0⟩
  | 15 => some ⟨5,0,2⟩
  | _ => geometry face i

#eval show IO Unit from do
  for face in [false,true] do
    let g := fixture face
    let some d := readback? g donor | throw (IO.userError "flat main donor")
    let some n := readback? g near | throw (IO.userError "flat near pendant")
    let some f := readback? g far | throw (IO.userError "flat distal pendant")
    unless readback? g (donor.map joint) == some d.swap &&
        readback? g (near.map joint) == some n.swap &&
        readback? g (far.map joint) == some f.swap && (n == f) == !face do
      throw (IO.userError "three-center exchange or relative face failed")
    -- Negative control: transpose the two distal directions a second time.
    -- The atom set still agrees, but this ranked row loses transport.
    let wrong := (far.map (swapAtom 8 10)).map joint
    unless readback? g wrong == some f && readback? g wrong != some f.swap do
      throw (IO.userError "wrong distal order escaped detection")
    IO.println s!"sameFace={face} donor={repr d} near={repr n} far={repr f} alike={n == f}; misordered distal row detected"

end CyclicOximePendantTransport
assert_kernel_only CyclicOximePendantTransport.Observation.transport
assert_kernel_only CyclicOximePendantTransport.opposite
assert_kernel_only CyclicOximePendantTransport.molecule_exchange
assert_kernel_only CyclicOximePendantTransport.three_hands
assert_kernel_only CyclicOximePendantTransport.preferred_keys
