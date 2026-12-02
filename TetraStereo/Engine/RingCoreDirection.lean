import TetraStereo.Engine.RingAlkeneAuxiliary
import TetraStereo.OneCenter.RawLocalizedActualConstructedKeyTransport

/-! Complete Rule 1a ties orient donor dependencies on a fixed occurrence tree. -/
namespace TetraStereo.Engine.RingCoreDirection
open TetraStereo.OneCenter TetraStereo.Engine RingCoreCopies
open RawMolecule (CanonicalSourceTree CanonicalSourceForest CanonicalBranchKey)
open RawLocalizedActualConstructedKeyTransport

mutual
  def nodes : CanonicalSourceTree → Nat
    | .node _ cs => 1 + forestNodes cs
  def forestNodes : CanonicalSourceForest → Nat
    | .nil => 0
    | .cons x xs => nodes x + forestNodes xs
end

private theorem root_mass (m : RawMolecule) (n : RawMolecule.CanonicalBranchNode) (k : CanonicalBranchKey)
    (h : m.canonicalRootKeyAuthoritative? n true = some k) : k.nodeCount = 1 := by
  cases e : m.canonicalRule1aLabelAuthoritative? n <;> simp [RawMolecule.canonicalRootKeyAuthoritative?,e] at h
  subst k
  rfl

mutual
  theorem ray_mass (m : RawMolecule) (t : CanonicalSourceTree) (k : CanonicalBranchKey)
      (h : rayKey? m t = some k) : k.nodeCount = nodes t := by
    cases t with
    | node n cs =>
      cases r : m.canonicalRootKeyAuthoritative? n true with
      | none => simp [rayKey?,r] at h
      | some root =>
        cases c : forestKeys? m cs with
        | none => simp [rayKey?,r,c] at h
        | some keys =>
          cases s : RawMolecule.sortCanonicalKeys? keys with
          | none => simp [rayKey?,r,c,s] at h
          | some sorted =>
            simp [rayKey?,r,c,s] at h
            subst k
            rw [assembleCanonicalBranchKey_nodeCount,root_mass m n root r,
              sum_nodeCount_eq_of_perm (RawMolecule.sortCanonicalKeys?_perm _ _ s),forest_mass m cs keys c]
            rfl
  theorem forest_mass (m : RawMolecule) (cs : CanonicalSourceForest) (ks : List CanonicalBranchKey)
      (h : forestKeys? m cs = some ks) : (ks.map CanonicalBranchKey.nodeCount).sum = forestNodes cs := by
    cases cs with
    | nil => simp [forestKeys?] at h; subst ks; rfl
    | cons t rest =>
      cases a : rayKey? m t with
      | none => simp [forestKeys?,a] at h
      | some k =>
        cases b : forestKeys? m rest with
        | none => simp [forestKeys?,a,b] at h
        | some tail =>
          simp [forestKeys?,a,b] at h
          subst ks
          simp [forestNodes,ray_mass m t k a,forest_mass m rest tail b]
end

private theorem weight_tie {α : Type*} (cmp : α → α → Ordering) (weight : α → Nat)
    (same : ∀ x y, cmp x y = .eq → weight x = weight y) (xs ys : List α)
    (h : xs.compareLex cmp ys = .eq) : (xs.map weight).sum = (ys.map weight).sum := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [List.compareLex]
  | cons x xs ih =>
    cases ys with
    | nil => simp [List.compareLex] at h
    | cons y ys =>
      cases e : cmp x y <;> simp [List.compareLex,e] at h
      exact congrArg₂ (· + ·) (same _ _ e) (ih _ h)

def tied (a b : CanonicalBranchKey) :=
  RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel a.rule1a b.rule1a = .eq

theorem tied_mass {m : RawMolecule} {t u : CanonicalSourceTree} {a b : CanonicalBranchKey}
    (x : rayKey? m t = some a) (y : rayKey? m u = some b) (h : tied a b) : nodes t = nodes u := by
  rw [← ray_mass m t a x,← ray_mass m u b y,nodeCount_eq_sum,nodeCount_eq_sum]
  apply weight_tie _ _ _ _ _ h
  intro v w eq
  have z := weight_tie _ (fun _ => 1) (fun _ _ _ => rfl) v w eq
  simpa using z

private theorem child_le {t : CanonicalSourceTree} {cs : CanonicalSourceForest} (h : t ∈ cs.toList) :
    nodes t ≤ forestNodes cs := by
  cases cs with
  | nil => simp [RawMolecule.CanonicalSourceForest.toList] at h
  | cons x xs =>
    simp [RawMolecule.CanonicalSourceForest.toList] at h
    rcases h with rfl | mem <;> simp only [forestNodes]
    · omega
    · have := child_le mem; omega
termination_by sizeOf cs

open private RingAlkeneAuxiliary.cut RingAlkeneAuxiliary.children RingAlkeneAuxiliary.source
  from TetraStereo.Engine.RingAlkeneAuxiliary

private theorem ofList_mass (ts : List CanonicalSourceTree) :
    forestNodes (.ofList ts) = (ts.map nodes).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [RawMolecule.CanonicalSourceForest.ofList,forestNodes,ih]

private theorem toList_mass (cs : CanonicalSourceForest) :
    (cs.toList.map nodes).sum = forestNodes cs := by
  cases cs with
  | nil => rfl
  | cons t ts => simp [RawMolecule.CanonicalSourceForest.toList,forestNodes,toList_mass ts]
termination_by sizeOf cs

private theorem cut_balance (back t c : CanonicalSourceTree) (h : c ∈ RingAlkeneAuxiliary.children t) :
    nodes (RingAlkeneAuxiliary.cut t c (some back)) + nodes c = nodes back + nodes t := by
  cases t with
  | node n cs =>
    change c ∈ cs.toList at h
    have perm := ((List.perm_cons_erase h).map nodes).sum_eq
    simp only [List.map_cons,List.sum_cons,toList_mass] at perm
    simp only [RingAlkeneAuxiliary.cut,RingAlkeneAuxiliary.children,RingAlkeneAuxiliary.source,
      Option.toList_some,List.cons_append,List.nil_append,nodes,ofList_mass,List.map_cons,List.sum_cons]
    omega

/-- Follow any number of edges within one production occurrence tree. At each
step the actual cut retains the parent and every unchosen sibling. -/
inductive Walk : CanonicalSourceTree → CanonicalSourceTree → CanonicalSourceTree → CanonicalSourceTree → Prop where
  | here : Walk b t b t
  | step : child ∈ RingAlkeneAuxiliary.children t →
      Walk (RingAlkeneAuxiliary.cut t child (some b)) child q u → Walk b t q u

private theorem remains_small (walk : Walk b t q u) (small : nodes t < nodes b) : nodes u < nodes q := by
  induction walk with
  | here => exact small
  | @step t child back q u h _ ih =>
    apply ih
    have bal := cut_balance back t child h
    cases t with
    | node n cs =>
      have bound := child_le (cs := cs) h
      simp only [nodes] at bal small
      omega

/-- Once a dependency enters one of two Rule-1a-tied rays, no descendant
can depend on the component leading back through that fork by a Rule-1a tie.
The comparison uses actual rerooted cut components. There are no assumptions
on their sizes, valences, original focus, or number of intervening edges. -/
theorem no_backward_tie {m : RawMolecule} {a b back forward : CanonicalBranchKey}
    (parent : Option CanonicalSourceTree)
    (first : rayKey? m t = some a) (second : rayKey? m u = some b) (same : tied a b)
    (_entered : t ∈ RingAlkeneAuxiliary.children fork)
    (sibling : u ∈ parent.toList ++ (RingAlkeneAuxiliary.children fork).erase t)
    (walk : Walk (RingAlkeneAuxiliary.cut fork t parent) t backTree (.node n cs))
    (child : v ∈ cs.toList) (readV : rayKey? m v = some forward)
    (readBack : rayKey? m backTree = some back) : ¬ tied back forward := by
  have eq := tied_mass first second same
  have inside : u ∈ (.ofList (parent.toList ++ (RingAlkeneAuxiliary.children fork).erase t) : CanonicalSourceForest).toList := by
    simpa using sibling
  have larger := child_le inside
  have start : nodes t < nodes (RingAlkeneAuxiliary.cut fork t parent) := by
    simp only [RingAlkeneAuxiliary.cut,nodes]
    omega
  have below := remains_small walk start
  have bound := child_le child
  intro tieBack
  have impossible := tied_mass readBack readV tieBack
  simp only [nodes] at below
  omega

private theorem walk_nodes (walk : Walk b t q u) : nodes u ≤ nodes t := by
  induction walk with
  | here => exact le_rfl
  | @step t child _ _ _ h _ ih =>
    cases t with
    | node n cs =>
      have bound := child_le (cs := cs) h
      simp only [nodes]
      omega

/-- A further complete tie anywhere inside the first tied ligand. Both
incidences at the later site are drawn from its full rerooted neighbourhood,
including the component back toward the original fork. The second incidence
must still be present after consuming the first. -/
inductive NextTiedRay (m : RawMolecule) : CanonicalSourceTree → CanonicalSourceTree → Prop where
  | next {parent : Option CanonicalSourceTree} {fork t u back x y : CanonicalSourceTree}
      {n : RawMolecule.CanonicalBranchNode} {cs : CanonicalSourceForest}
      {a b c d : CanonicalBranchKey}
      (first : rayKey? m t = some a) (second : rayKey? m u = some b) (same : tied a b)
      (entered : t ∈ RingAlkeneAuxiliary.children fork)
      (other : u ∈ parent.toList ++ (RingAlkeneAuxiliary.children fork).erase t)
      (walk : Walk (RingAlkeneAuxiliary.cut fork t parent) t back (.node n cs))
      (one : x ∈ back :: cs.toList) (two : y ∈ (back :: cs.toList).erase x)
      (readX : rayKey? m x = some c) (readY : rayKey? m y = some d) (again : tied c d) :
      NextTiedRay m x t

theorem next_strictly_smaller (step : NextTiedRay m x t) : nodes x < nodes t := by
  cases step with
  | @next parent fork t u back x y n cs a b c d first second same entered other walk one two readX readY again =>
    rcases List.mem_cons.mp one with hx | child
    · subst x
      have hy : y ∈ cs.toList := by simpa using two
      exact False.elim ((no_backward_tie parent first second same entered other walk hy readY readX) again)
    · have below := walk_nodes walk
      have bound := child_le child
      simp only [nodes] at below
      omega

/-- Successive dependencies between complete Rule 1a ties admit recursion
on the actual number of occurrences committed to the next ligand. -/
theorem ties_wellFounded (m : RawMolecule) : WellFounded (NextTiedRay m) :=
  Subrelation.wf (fun step => next_strictly_smaller step) (measure nodes).wf

end TetraStereo.Engine.RingCoreDirection
assert_kernel_only TetraStereo.Engine.RingCoreDirection.no_backward_tie
assert_kernel_only TetraStereo.Engine.RingCoreDirection.ties_wellFounded
