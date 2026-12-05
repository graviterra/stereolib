import TetraStereo.Engine.RingAuxiliaryClosureChoice

/-! Independence of the final oxime arm comparison from the Rule 1b metric
at each otherwise unresolved auxiliary occurrence. -/
namespace TetraStereo.Engine.RingOximeClosureChoices
open OneCenter RawMolecule RingAlkeneAuxiliary RingAlkeneDonors RingRetainedStereoDecision
open LocalizedGenericMarkedRecalculation (Geometry readback? mirror)
open RingAuxiliaryClosureChoice (Metric keysAt? ranks?)
open private coreTree? saturatedArmKey? saturatedSite? compileDonorArm? source from TetraStereo.Engine.RingAlkeneAuxiliary
open private profile? from TetraStereo.Engine.RingAlkeneDonors

/-- Reuse an established site. At a stalled occurrence, recover each actual
duplicate origin in the complete view and demand four strictly ordered rays. -/
def site? (m : RawMolecule) (root : Nat) (v t : CanonicalSourceTree) (metric : Metric) : Option Site := do
  if let some existing := saturatedSite? m root v t then return existing
  let path := (source t).history.reverse.tail
  let c ← RingTwoSidedDonors.follow? path ⟨v,none⟩
  guard (c.tree == t)
  let rs ← ranks? (← keysAt? m root path metric v c)
  let order ← rs.permutations'.find? fun row => row.map (·.priority) == [3,2,1,0]
  return .fixed (order.map (·.atom))

def arm? (m : RawMolecule) (root first : Nat) (v : CanonicalSourceTree) (metric : Metric) :=
  compileDonorArm? m v (fun _ _ _ => some none) first (fun t _ => site? m root v t metric)

mutual
  /-- Choose the frame at each individual occurrence independently, preserving
  both child ranks and the full tree shape. -/
  def variants : Tree → Tree → List Tree
    | .node s f,.node t g =>
      let rest := forestVariants f g
      (if s == t then [s] else [s,t]).flatMap fun k => rest.map (.node k)
  def forestVariants : Forest → Forest → List Forest
    | .nil,.nil => [.nil]
    | .cons a b x f,.cons c d y g =>
      if a == c && b == d then
        let rest := forestVariants f g
        (variants x y).flatMap fun k => rest.map (.cons a b k)
      else []
    | _,_ => []
end

mutual
  inductive Mix : Tree → Tree → Tree → Prop where
    | node (site : u = s ∨ u = t) (kids : ForestMix f g h) :
        Mix (.node s f) (.node t g) (.node u h)
  inductive ForestMix : Forest → Forest → Forest → Prop where
    | nil : ForestMix .nil .nil .nil
    | cons (child : Mix x y z) (tail : ForestMix f g h) :
        ForestMix (.cons a b x f) (.cons a b y g) (.cons a b z h)
end

mutual
  theorem Mix.mem {x y z} (w : Mix x y z) : z ∈ variants x y := by
    cases w with
    | node choose kids =>
      simp only [variants,List.mem_flatMap,List.mem_map]
      rename_i u s t f g h
      refine ⟨u,?_,h,kids.mem,rfl⟩
      split <;> simp_all
  theorem ForestMix.mem {f g h} (w : ForestMix f g h) : h ∈ forestVariants f g := by
    cases w with
    | nil => simp [forestVariants]
    | cons child tail =>
      simp only [forestVariants,beq_self_eq_true,Bool.and_self,if_true,List.mem_flatMap,List.mem_map]
      exact ⟨_,child.mem,_,tail.mem,rfl⟩
end

abbrev Reading := Result × Result

private def common? {α β : Type} [DecidableEq β] (xs : List α) (read : α → Option β) : Option β := do
  let x ← xs.head?
  let v ← read x
  guard (xs.all fun a => read a == some v)
  return v

private theorem common_all {α β : Type} [DecidableEq β] {xs : List α} {read : α → Option β} {v}
    (ok : common? xs read = some v) {x} (mem : x ∈ xs) : read x = some v := by
  unfold common? at ok
  iterate 2 obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,yes,out⟩ := Option.bind_eq_some_iff.mp ok
  cases out
  have all : ∀ a ∈ xs, read a = some v := by simpa [guard] using yes
  exact all x mem

private def profiles? (depth : Nat) (g : Geometry) (t : Tree) := do
  return (← profile? (readback? g) depth 0 0 t, ← profile? (readback? (mirror g)) depth 0 0 t)

private def decideBoth? (a b : ArmProfile × ArmProfile) : Option Reading := do
  return (← decide? a.1 b.1 false, ← decide? a.2 b.2 false)

def mixed? (depth : Nat) (g : Geometry) (l l' r r' : Tree) : Option Reading := do
  let left ← (variants l l').mapM (profiles? depth g)
  let right ← (variants r r').mapM (profiles? depth g)
  common? left fun a => common? right (decideBoth? a)

theorem mixed_sound {depth g l l' r r' reading} (ok : mixed? depth g l l' r r' = some reading)
    {x y} (left : Mix l l' x) (right : Mix r r' y) :
    compareTrees? depth x y g = some reading.1 ∧ compareTrees? depth x y (mirror g) = some reading.2 := by
  unfold mixed? at ok
  obtain ⟨ls,lh,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rs,rh,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,ha,ax⟩ := RingRetainedReferenceGroup.forInput lh left.mem
  obtain ⟨b,hb,bx⟩ := RingRetainedReferenceGroup.forInput rh right.mem
  have both := common_all (common_all ok ha) hb
  unfold profiles? at ax bx
  obtain ⟨_,p,ax⟩ := Option.bind_eq_some_iff.mp ax
  obtain ⟨_,q,ax⟩ := Option.bind_eq_some_iff.mp ax
  obtain ⟨_,u,bx⟩ := Option.bind_eq_some_iff.mp bx
  obtain ⟨_,v,bx⟩ := Option.bind_eq_some_iff.mp bx
  cases ax; cases bx
  unfold decideBoth? at both
  obtain ⟨_,a,both⟩ := Option.bind_eq_some_iff.mp both
  obtain ⟨_,b,out⟩ := Option.bind_eq_some_iff.mp both
  cases out
  simp [compareTrees?,compareHands?,p,q,u,v,a,b]

def view? (m : RawMolecule) (root first second : Nat) (g : Geometry) (v : CanonicalSourceTree) : Option Reading := do
  let arm := arm? m root
  mixed? (m.atomCount+2) g (← arm first v .construction) (← arm first v .auxiliary)
    (← arm second v .construction) (← arm second v .auxiliary)

def raw? (m : RawMolecule) (i n first second : Nat) (g : Geometry) : Option Reading := do
  let left ← saturatedArmKey? m i first
  let right ← saturatedArmKey? m i second
  guard (compareCanonicalBranchKeys? left right == some .eq)
  let tree ← coreTree? m i [(i,n)]
  RingCoreCopies.projectionConsensus? [(i,n)] tree (view? m i first second g)

theorem raw_source {m i n first second g reading} (ok : raw? m i n first second g = some reading) :
    ∃ tree, coreTree? m i [(i,n)] = some tree ∧ ∀ chosen, chosen.Sublist [(i,n)] →
      let v := RingCoreCopies.project (RingCoreCopies.joins [(i,n)]) (RingCoreCopies.joins chosen) tree
      ∃ l l' r r', arm? m i first v .construction = some l ∧ arm? m i first v .auxiliary = some l' ∧
        arm? m i second v .construction = some r ∧ arm? m i second v .auxiliary = some r' ∧
        ∀ x y, Mix l l' x → Mix r r' y →
          compareTrees? (m.atomCount+2) x y g = some reading.1 ∧
          compareTrees? (m.atomCount+2) x y (mirror g) = some reading.2 := by
  unfold raw? at ok
  iterate 3 obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tree,root,ok⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨tree,root,?_⟩
  intro chosen sub
  have hit := (RingCoreCopies.projectionConsensus_iff ..).mp ok chosen sub
  unfold view? at hit
  obtain ⟨l,hl,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨lt,hlt,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨rt,hrt,hit⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨l,lt,r,rt,hl,hlt,hr,hrt,fun _ _ => mixed_sound hit⟩

end TetraStereo.Engine.RingOximeClosureChoices
assert_kernel_only TetraStereo.Engine.RingOximeClosureChoices.raw_source
