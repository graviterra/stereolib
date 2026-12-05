import TetraStereo.Engine.RingAlkeneRefinement

/-! Certify complete constitutional alkene decisions, including Rule 2,
when every mixed-policy comparison used by the recursive sort agrees. -/
namespace TetraStereo.Engine.RingAlkeneUniformOrder
open OneCenter RawMolecule RingAlkeneRefinement RingMixedPrecedence
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private insert sort each from TetraStereo.Engine.RingMixedLigandOrder
open private first history from TetraStereo.Engine.RingAlkeneRefinement

abbrev Comparator := CanonicalBranchKey → CanonicalBranchKey → Option Ordering

/-- Only successful partial comparisons constrain the total refinement. -/
def Extends (cmp : Comparator) (late : Later) :=
  ∀ a b o, cmp a b = some o → order late a b = o

private theorem ins_ok {cmp late} (h : Extends cmp late) (a bs ks)
    (ok : insert cmp a bs = some ks) : bs.orderedInsert (first late) a = ks := by
  induction bs generalizing ks with
  | nil => exact Option.some.inj ok
  | cons b bs ih =>
    change ((cmp a b).bind fun o => if o == .lt then
      (insert cmp a bs).bind (fun xs => some (b::xs)) else some (a::b::bs)) = some ks at ok
    cases hit : cmp a b with
    | none => simp [hit] at ok
    | some o =>
      have eqn := h a b o hit
      cases o with
      | lt =>
        cases sub : insert cmp a bs with
        | none => simp [hit,sub] at ok
        | some tail => simpa [first,eqn,hit,sub,ih _ sub] using ok
      | eq | gt => simpa [first,eqn,hit] using ok

private theorem sort_ok {cmp late} (h : Extends cmp late) (ks out)
    (ok : sort cmp ks = some out) : ks.insertionSort (first late) = out := by
  induction ks generalizing out with
  | nil => simpa [sort] using ok
  | cons a as ih =>
    obtain ⟨xs,hs,ins⟩ := Option.bind_eq_some_iff.mp ok
    rw [List.insertionSort_cons,ih _ hs]
    exact ins_ok h _ _ _ ins

private def checked (cmp : Comparator) (m : RawMolecule) (obs : CanonicalBranchNode → Option Nat) :
    Nat → CanonicalBranchNode → Option CanonicalBranchKey
  | 0,n => if m.canonicalTerminal n then m.canonicalRootKeyAuthoritativeWithRule1b? obs n true else none
  | k+1,n => do
    let root ← m.canonicalRootKeyAuthoritativeWithRule1b? obs n true
    if m.canonicalTerminal n then return root
    let cs := m.canonicalChildren n
    guard (cs.length ≤ authoritativeChildSlots)
    return assembleCanonicalBranchKey root (← sort cmp (← cs.mapM (checked cmp m obs k)))

private theorem checked_ok {cmp late} (ext : Extends cmp late) (m obs fuel n k)
    (ok : checked cmp m obs fuel n = some k) : build late m obs fuel n = some k := by
  induction fuel generalizing n k with
  | zero => exact ok
  | succ fuel ih =>
    cases root : m.canonicalRootKeyAuthoritativeWithRule1b? obs n true with
    | none => simp [checked,root] at ok
    | some v =>
      cases term : m.canonicalTerminal n with
      | true => simpa [checked,build,root,term] using ok
      | false =>
        by_cases width : (m.canonicalChildren n).length ≤ authoritativeChildSlots
        · cases kids : (m.canonicalChildren n).mapM (checked cmp m obs fuel) with
          | none => simp [checked,root,term,width,guard,kids] at ok
          | some ks =>
            cases sorted : sort cmp ks with
            | none => simp [checked,root,term,width,guard,kids,sorted] at ok
            | some out =>
              have agree := each ih _ _ kids
              simpa [checked,build,root,term,width,guard,kids,sorted,agree,sort_ok ext _ _ sorted] using ok
        · simp [checked,root,term,width,guard] at ok

private def arm? (cmp : Comparator) (m : RawMolecule) (hist : List Nat) (a : Nat) := do
  let n ← RingChemicalPriority.occurrence? m (hist ++ [a])
  checked cmp m representedRule1bObservation (m.atomCount+1) n

def rank (cmp : Comparator) (m : RawMolecule) : Rank := fun h a b => do
  cmp (← arm? cmp m h a) (← arm? cmp m h b)

theorem rank_ok {cmp late} (ext : Extends cmp late) {m h a b o} (ok : rank cmp m h a b = some o) :
    pair late m h a b = some o := by
  have same (id k) (hit : arm? cmp m h id = some k) : arm late m h id = some k := by
    obtain ⟨n,hn,hk⟩ := Option.bind_eq_some_iff.mp hit
    simp [arm,hn,checked_ok ext _ _ _ _ _ hk]
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,hy,last⟩ := Option.bind_eq_some_iff.mp rest
  simp [pair,same a x hx,same b y hy,ext _ _ _ last]

theorem bond_ok {cmp late} (ext : Extends cmp late) {m f l r z}
    (ok : bond (rank cmp m) f l r = some z) : bond (pair late m) f l r = some z := by
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,hy,last⟩ := Option.bind_eq_some_iff.mp rest
  simpa [bond,rank_ok ext hx,rank_ok ext hy] using last

/-- A total completion of a mixed policy. Successful certificates give
the same answer with any fallback on an unavailable table. -/
def completion (p : Policy) (fallback : Later) : Later :=
  fun a b => (RingMixedLigandOrder.byPolicy? p a b).getD (fallback a b)

open private policy_ext from TetraStereo.Engine.RingMixedLigandOrder
open private project from TetraStereo.Engine.RingRationalLigand

theorem policy_extends (p : Policy) (fallback : Later) :
    Extends RingMixedPrecedence.compare? (completion p fallback) := by
  intro a b o ok
  have hit := policy_ext p a b o ok
  have atom := RingRationalLigand.compare_projection a.rule1a b.rule1a
  unfold order
  change RingRationalLigand.compareTable (project a) (project b) = _ at atom
  rw [atom]
  cases z : compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a <;>
    simp_all [completion,RingMixedPrecedence.compare?]

/-- Use the atomic projection whenever it decides. A tied pair requires
a uniform full-key comparison, including the recursive sibling sorts. -/
def senior (m : RawMolecule) : Rank := fun h a b =>
  match RingAlkeneSphereAudit.raw? m h a b with
  | some (.first _ left) => some (if left then .gt else .lt)
  | _ => rank RingMixedPrecedence.compare? m h a b

private theorem senior_ok {m h a b o} (ok : senior m h a b = some o)
    (p : Policy) (fallback : Later) : pair (completion p fallback) m h a b = some o := by
  unfold senior at ok
  split at ok
  · rename_i _ left hit
    exact (first_decides (completion p fallback) hit).trans ok
  · exact rank_ok (policy_extends p fallback) ok

inductive Layout where
  | fresh | entered | leftEntered | rightEntered | suppressed
  deriving DecidableEq, Repr

def Layout.read (k : Layout) (cmp : RawMolecule → Rank) (m : RawMolecule) (f : RingAlkeneRefinement.Frame) :=
  match k with
  | .fresh => bond (cmp m) f false false
  | .entered => bond (cmp m) f true true
  | .leftEntered => bond (cmp m) f true false
  | .rightEntered => bond (cmp m) f false true
  | .suppressed => bond (cmp (RingAlkeneConfiguration.withoutAxisPi m f.p f.q)) f false false

private def layouts := [Layout.fresh,.entered,.leftEntered,.rightEntered,.suppressed]

/-- A geometric E/Z assignment must agree across the five modeled
root/axis treatments and every mixed precedence used within them. -/
def fromRaw? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option AlkeneEZ := do
  let f ← frame m g i j
  let z ← Layout.fresh.read senior m f
  guard (layouts.all (fun l => l.read senior m f == some z))
  return z

theorem consensus_all {m g i j z} (hit : fromRaw? m g i j = some z) (l : Layout) (p : Policy) (fallback : Later) :
    (frame m g i j).bind (l.read (pair (completion p fallback)) m) = some z := by
  obtain ⟨f,hf,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨x,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,allOk,fin⟩ := Option.bind_eq_some_iff.mp rest
  change some x = some z at fin
  have zx := Option.some.inj fin
  subst z
  have all' : layouts.all (fun k => k.read senior m f == some x) := by
    simpa [guard] using allOk
  have chosen : l.read senior m f = some x := beq_iff_eq.mp
    (List.all_eq_true.mp all' l (by cases l <;> simp [layouts]))
  have lift (mol : RawMolecule) (left right : Bool) (ok : bond (senior mol) f left right = some x) :
      bond (pair (completion p fallback) mol) f left right = some x := by
    obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,hb,last⟩ := Option.bind_eq_some_iff.mp rest
    simpa [bond,senior_ok ha p fallback,senior_ok hb p fallback] using last
  rw [hf,Option.bind_some]
  cases l <;> exact lift _ _ _ chosen

end TetraStereo.Engine.RingAlkeneUniformOrder
assert_kernel_only TetraStereo.Engine.RingAlkeneUniformOrder.bond_ok
assert_kernel_only TetraStereo.Engine.RingAlkeneUniformOrder.policy_extends
assert_kernel_only TetraStereo.Engine.RingAlkeneUniformOrder.consensus_all
