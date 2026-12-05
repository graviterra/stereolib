import TetraStereo.Engine.RingDonorCentroid

/-! Read a tetrahedral donor in either direction on a fixed saturated
occurrence tree. The original chemical root still supplies all histories. -/
namespace TetraStereo.Engine.RingTwoSidedDonors
open OneCenter RawMolecule RingDonorCentroid RingCoreDirection RingAlkeneDonors
open private RingAlkeneAuxiliary.coreTree? RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children
  RingAlkeneAuxiliary.cut RingAlkeneAuxiliary.saturatedSite? RingAlkeneAuxiliary.donorBranch?
  RingAlkeneAuxiliary.DonorBranch.tree RingAlkeneAuxiliary.incidentAt?
  from TetraStereo.Engine.RingAlkeneAuxiliary
open private RingAlkeneDonors.Site.labels? RingAlkeneDonors.profile? RingAlkeneDonors.packProfile
  RingAlkeneDonors.bind_extends RingAlkeneDonors.mapM_extends RingAlkeneDonors.labels_extend
  RingAlkeneDonors.profile_extends from TetraStereo.Engine.RingAlkeneDonors
open private child_le toList_mass walk_nodes remains_small from TetraStereo.Engine.RingCoreDirection

/-- Each further tied pair consumes two separate occurrences in the containing
arm, even when the two occurrences carry identical records. -/
theorem next_half (step : NextTiedRay m x t) : 2 * nodes x + 1 ≤ nodes t := by
  cases step with
  | @next parent fork t u back x y n cs a b c d first second same entered other walk one two rx ry again =>
    have pair := tied_mass rx ry again
    have startEq := tied_mass first second same
    have mem : u ∈ (.ofList (parent.toList ++ (RingAlkeneAuxiliary.children fork).erase t) :
        CanonicalSourceForest).toList := by simpa using other
    have inside := child_le mem
    have start : nodes t < nodes (RingAlkeneAuxiliary.cut fork t parent) := by
      simp only [RingAlkeneAuxiliary.cut,nodes]; omega
    have big := remains_small walk start
    have below := walk_nodes walk
    simp only [nodes] at big below
    have different : x ≠ back := by
      rintro rfl
      have hy : y ∈ cs.toList := by simpa using two
      have := child_le hy
      omega
    have hx := (List.mem_cons.mp one).resolve_left different
    have rest : y ∈ back :: cs.toList.erase x := by
      rw [List.erase_cons_tail (by simpa using Ne.symm different : ¬(back == x) = true)] at two
      exact two
    have hy : y ∈ cs.toList.erase x := by
      apply (List.mem_cons.mp rest).resolve_left
      rintro rfl
      have := child_le hx
      omega
    have mass := ((List.perm_cons_erase hx).map nodes).sum_eq
    simp only [List.map_cons,List.sum_cons,toList_mass] at mass
    have bound := List.single_le_sum (fun _ _ => Nat.zero_le _) (nodes y) (List.mem_map.mpr ⟨y,hy,rfl⟩ :
      nodes y ∈ ((cs.toList.erase x).map nodes))
    omega

/-- Consume only real, uniquely identified steps from the chemical root. -/
def follow? : List Nat → Cursor → Option Cursor
  | [],c => some c
  | a::path,c => do
    let [u] := (RingAlkeneAuxiliary.children c.tree).filter fun u =>
      !(RingAlkeneAuxiliary.source u).forcedLeaf && (RingAlkeneAuxiliary.source u).atom == a | none
    follow? path (c.enter u)

theorem follow_incident (path : List Nat) (c : Cursor) :
    (follow? path c).map Cursor.sides = RingAlkeneAuxiliary.incidentAt? path c.back c.tree := by
  induction path generalizing c with
  | nil => rfl
  | cons a path ih =>
    simp only [follow?,RingAlkeneAuxiliary.incidentAt?]
    generalize ((RingAlkeneAuxiliary.children c.tree).filter fun u =>
      !(RingAlkeneAuxiliary.source u).forcedLeaf && (RingAlkeneAuxiliary.source u).atom == a) = kids
    cases kids with
    | nil => rfl
    | cons u tail => cases tail with
      | nil => exact ih (c.enter u)
      | cons => rfl

private def needsProfile (rays : List Ray) (i : Nat) : Bool :=
  rays.any fun a => a.child == some i && rays.any fun b => a.atom != b.atom && a.priority == b.priority

/-- Compile a site once. Compile a component only if the site's earlier
priorities tie it with a distinct physical ray. Strict comparisons in
`rayOrder?` return before either child index is read. -/
structure Plan where
  site : Site
  arms : List (Option Tree)
  depth : Nat

def Plan.labels? (p : Plan) (read : Hands) := do
  let profiles ← p.arms.mapM fun arm => match arm with
    | none => some (RingAlkeneDonors.packProfile 0 0 [] none)
    | some t => RingAlkeneDonors.profile? read p.depth 0 0 t
  RingAlkeneDonors.Site.labels? read profiles p.site



theorem Plan.labels_extend (p : Plan) {f g : Hands} (extendsRead : ∀ a b, f a = some b → g a = some b)
    {out} (ok : p.labels? f = some out) : p.labels? g = some out := by
  unfold Plan.labels? at ok ⊢
  apply RingAlkeneDonors.bind_extends (RingAlkeneDonors.mapM_extends _ ?_) _ out ok
  · intro arm
    cases arm with
    | none => exact fun _ h => h
    | some t => exact RingAlkeneDonors.profile_extends extendsRead p.depth 0 0 t
  · intro cs
    exact RingAlkeneDonors.labels_extend extendsRead cs p.site

/-- Compile at a cursor on a supplied chemical construction. -/
def planAt? (m : RawMolecule) (root : Nat) (view : CanonicalSourceTree) (c : Cursor) : Option Plan := do
  let site ← RingAlkeneAuxiliary.saturatedSite? m root view c.oriented
  let depth := 2*m.atomCount + 3
  let .dependent rays := site | return ⟨site,[],depth⟩
  let arms ← c.sides.zipIdx.mapM fun (side,i) => do
    if !needsProfile rays i then return none
    let near := RingAlkeneAuxiliary.cut c.oriented side none
    let branch ← RingAlkeneAuxiliary.donorBranch? m (fun _ _ _ => some none)
      (fun t _ => RingAlkeneAuxiliary.saturatedSite? m root view t) depth near side none
    return some (RingAlkeneAuxiliary.DonorBranch.tree branch)
  return ⟨site,arms,depth⟩

def plan? (m : RawMolecule) (root : Nat) (path : List Nat) : Option Plan := do
  guard (RingAlkeneConfiguration.supportedWithIsotopes m && m.bonds.all (·.kind == .single))
  let view ← RingAlkeneAuxiliary.coreTree? m root []
  let c ← follow? path ⟨view,none⟩
  planAt? m root view c

def fromRaw? (m : RawMolecule) (g : SpatialConfiguration) (root : Nat) (path : List Nat) := do
  let p ← plan? m root path
  p.labels? (LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?))

end TetraStereo.Engine.RingTwoSidedDonors
assert_kernel_only TetraStereo.Engine.RingTwoSidedDonors.next_half
assert_kernel_only TetraStereo.Engine.RingTwoSidedDonors.follow_incident
assert_kernel_only TetraStereo.Engine.RingTwoSidedDonors.Plan.labels_extend
