import TetraStereo.Engine.RingOximeClosureOrbits

/-! Independent distance-origin choices on distinct constitutional path orbits. -/
namespace TetraStereo.Engine.RingOximeClosureClasses
open RingOximeClosureOrbits RingAuxiliaryClosureChoice
open OneCenter RawMolecule
open private common? common_all from TetraStereo.Engine.RingOximeClosureChoices
open private common_of_all from TetraStereo.Engine.RingOximeClosureFamily

abbrev Policy := Path → Metric

def overlay (paths : List Path) (value : Metric) (fallback : Policy) : Policy :=
  fun p => if p ∈ paths then value else fallback p

def policies : List (List Path) → List Policy
  | [] => [fun _ => .construction]
  | b::bs => (policies bs).flatMap fun pol => [overlay b .construction pol,overlay b .auxiliary pol]

theorem policy_count (bs) : (policies bs).length = 2^bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [policies,List.length_flatMap,List.sum_replicate,ih,pow_succ]

private theorem outside_default {bs pol p} (ht : pol ∈ policies bs) (out : p ∉ bs.flatten) :
    pol p = .construction := by
  induction bs generalizing pol with
  | nil =>
    simp [policies] at ht
    subst pol
    rfl
  | cons b bs ih =>
    simp only [policies,List.mem_flatMap,List.mem_cons,List.mem_nil_iff,or_false] at ht
    obtain ⟨t,mem,h⟩ := ht
    have absent : p ∉ b ∧ p ∉ bs.flatten := by simpa using out
    rcases h with rfl | rfl <;> simp [overlay,absent.1,ih mem absent.2]

/-- Distinct policies as functions, whenever the classes are disjoint and inhabited. -/
theorem policies_nodup {bs : List (List Path)} (disjoint : bs.flatten.Nodup)
    (inhabited : ∀ b ∈ bs, ∃ p, p ∈ b) : (policies bs).Nodup := by
  induction bs with
  | nil => simp [policies]
  | cons b bs ih =>
    have nd := List.nodup_append.mp disjoint
    obtain ⟨p,hp⟩ := inhabited b (by simp)
    have tail := ih nd.2.1 (fun b hb => inhabited b (List.mem_cons_of_mem _ hb))
    apply List.nodup_flatMap.mpr
    constructor
    · intro t _
      have ne : overlay b .construction t ≠ overlay b .auxiliary t := by
        intro eqn
        have atp := congrFun eqn p
        simp [overlay,hp] at atp
      simp [ne]
    · apply List.Pairwise.imp_of_mem _ tail
      intro t u ht hu ne z left right
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at left right
      have unequal (v w) : overlay b v t ≠ overlay b w u := by
        intro both
        apply ne
        funext q
        by_cases h : q ∈ b
        · have outside : q ∉ bs.flatten := fun mem => nd.2.2 q h q mem rfl
          exact (outside_default ht outside).trans (outside_default hu outside).symm
        · simpa [overlay,h] using congrFun both q
      rcases left with rfl | rfl <;> rcases right with eqn | eqn <;> exact unequal _ _ eqn

def Stable (gens : List (Nat → Nat)) (b : List Path) :=
  ∀ p q, Step gens p q → (p ∈ b ↔ q ∈ b)

def Connected (gens : List (Nat → Nat)) (b : List Path) :=
  ∃ anchor, ∀ pol, Covariant gens pol → ∀ p ∈ b, pol p = pol anchor

theorem policies_covariant {gens bs pol} (stable : ∀ b ∈ bs, Stable gens b) (mem : pol ∈ policies bs) :
    Covariant gens pol := by
  induction bs generalizing pol with
  | nil =>
    simp [policies] at mem
    subst pol
    exact fun _ _ _ => rfl
  | cons b bs ih =>
    simp only [policies,List.mem_flatMap,List.mem_cons,List.mem_nil_iff,or_false] at mem
    obtain ⟨tail,ht,eqn⟩ := mem
    have next := ih (fun c hc => stable c (List.mem_cons_of_mem _ hc)) ht
    have move (v) : Covariant gens (overlay b v tail) := by
      intro p q edge
      have same := stable b (by simp) p q edge
      simp only [overlay,same,next p q edge]
    rcases eqn with rfl | rfl <;> apply move

theorem policies_cover {gens bs pol} (connected : ∀ b ∈ bs, Connected gens b) (cov : Covariant gens pol) :
    ∃ candidate ∈ policies bs, ∀ p ∈ bs.flatten, candidate p = pol p := by
  induction bs with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons b bs ih =>
    obtain ⟨tail,ht,agree⟩ := ih (fun c hc => connected c (List.mem_cons_of_mem _ hc))
    obtain ⟨anchor,law⟩ := connected b (by simp)
    refine ⟨overlay b (pol anchor) tail,List.mem_flatMap.mpr ⟨tail,ht,?_⟩,?_⟩
    · cases pol anchor <;> simp
    · intro p mem
      by_cases inside : p ∈ b
      · simpa [overlay,inside] using (law pol cov p inside).symm
      · exact (if_neg inside).trans (agree p (by simpa [inside] using mem))

def consensus? {α : Type} [DecidableEq α] (bs : List (List Path)) (read : (Path → Option Metric) → Option α) :=
  common? (policies bs) fun pol => read (restrictPolicy bs.flatten pol)

theorem consensus_iff {α : Type} [DecidableEq α] {gens bs read} {k : α}
    (connected : ∀ b ∈ bs, Connected gens b) (stable : ∀ b ∈ bs, Stable gens b) :
    consensus? bs read = some k ↔ ∀ pol, Covariant gens pol → read (restrictPolicy bs.flatten pol) = some k := by
  constructor
  · intro hit pol cov
    obtain ⟨t,ht,agree⟩ := policies_cover connected cov
    have same : restrictPolicy bs.flatten t = restrictPolicy bs.flatten pol := by
      funext p
      by_cases h : p ∈ bs.flatten
      · simp [restrictPolicy,h,agree p h]
      · simp [restrictPolicy,h]
    rw [← same]
    exact common_all hit ht
  · intro all
    obtain ⟨_,member,_⟩ := policies_cover connected (pol := fun _ => .construction) (fun _ _ _ => rfl)
    exact common_of_all member (fun c hc => all c (policies_covariant stable hc))

/-- Explore the unrestricted generator images, including intermediate paths
absent from the input inventory. Stop when there are no new images. -/
def grow (gens : List (Nat → Nat)) : Nat → List Path → List Path
  | 0,seen => seen
  | d+1,seen =>
    let images := seen.flatMap fun p => gens.map (fun f => p.map f)
    if images.all seen.contains then seen else grow gens d (images ++ seen).dedup

private theorem grow_constant {gens pol} (cov : Covariant gens pol) (v : Metric) (d : Nat) {seen : List Path}
    (h : ∀ p ∈ seen, pol p = v) : ∀ p ∈ grow gens d seen, pol p = v := by
  induction d generalizing seen with
  | zero => exact h
  | succ d ih =>
    rw [grow]
    split
    · exact h
    · apply ih
      simp only [List.mem_dedup,List.mem_append,List.mem_flatMap,List.mem_map]
      rintro p (⟨q,hq,f,hf,rfl⟩ | hp)
      · exact (cov q _ ⟨f,hf,rfl⟩).symm.trans (h q hq)
      · exact h p hp

def classes (n : Nat) (gs : List (Nat → Nat)) : List Path → List (List Path)
  | [] => []
  | p::ps =>
    let rest := classes n gs ps
    if rest.any (·.contains p) then rest else grow gs (n^p.length) [p] :: rest

theorem classes_connected {n gs seeds} : ∀ b ∈ classes n gs seeds, Connected gs b := by
  induction seeds with
  | nil => simp [classes]
  | cons p ps ih =>
    rw [classes]
    split
    · exact ih
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | prev
      · exact ⟨p,fun pol h => grow_constant h (pol p) _ (by simp)⟩
      · exact ih b prev

def closed (gs : List (Nat → Nat)) (b : List Path) : Bool :=
  b.all fun p => gs.all fun f => b.contains (p.map f)

theorem stable_of_closed {gs b} (inv : ∀ f ∈ gs, Function.Involutive f) (ok : closed gs b = true) : Stable gs b := by
  have move : ∀ p ∈ b, ∀ f ∈ gs, p.map f ∈ b := by simpa [closed] using ok
  rintro p q ⟨f,hf,rfl⟩
  refine ⟨fun hp => move p hp f hf,fun hp => ?_⟩
  have twice (p : Path) : (p.map f).map f = p := by
    induction p with
    | nil => rfl
    | cons a as ih => simp [inv f hf a,ih]
  exact twice p ▸ move _ hp f hf

/-- Fix indices beyond the end of the molecule, so each verified finite
involution acts as an involution on every natural-number address. -/
def extend (n : Nat) (f : Nat → Nat) (j : Nat) := if j < n then f j else j

theorem extend_involutive {m i n l r f} (ok : preserves m i n l r f = true) :
    Function.Involutive (extend m.atomCount f) := by
  simp only [preserves,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,beq_iff_eq] at ok
  have each := ok.2
  intro j
  by_cases h : j < m.atomCount
  · have atj := each j h
    simp [extend,h,atj.1.1.1,atj.1.1.2]
  · simp [extend,h]

structure Partition where
  generators : List (Nat → Nat)
  blocks : List (List Path)

def partition? (m : RawMolecule) (i n l r : Nat) (gens : List (Nat → Nat)) (seeds : List Path) : Option Partition := do
  guard (gens.all (preserves m i n l r) && seeds.all (fun p => p.all (· < m.atomCount)))
  let gs := gens.map (extend m.atomCount)
  let bs := classes m.atomCount gs seeds
  guard (bs.all (closed gs) && seeds.all bs.flatten.contains)
  return ⟨gs,bs⟩

theorem partition_laws {m i n l r gs paths part}
    (hit : partition? m i n l r gs paths = some part) :
    (∀ b ∈ part.blocks, Connected part.generators b) ∧ (∀ b ∈ part.blocks, Stable part.generators b) := by
  unfold partition? at hit
  obtain ⟨_,valid,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,finished,out⟩ := Option.bind_eq_some_iff.mp hit
  cases out
  have valid' : ∀ f ∈ gs, preserves m i n l r f = true := by
    simp [guard] at valid
    exact valid.1
  have inv : ∀ f ∈ gs.map (extend m.atomCount), Function.Involutive f := by
    rintro _ hf
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp hf
    exact extend_involutive (valid' f mem)
  refine ⟨classes_connected,fun b hb => stable_of_closed inv ?_⟩
  simp [guard] at finished
  exact finished.1 b hb

open LocalizedGenericMarkedRecalculation (Geometry)
open RingOximeClosureChoices (Reading)
open private compile? from TetraStereo.Engine.RingCyclicOxime
open private coreTree? source children from TetraStereo.Engine.RingAlkeneAuxiliary
open private side? pairing? from TetraStereo.Engine.RingMonoalkeneReport
open private disputed? from TetraStereo.Engine.RingOximeClosureOrbits

/-- Enumerate heavy-atom bijections compatible with all already mapped bonds.
The candidate lists include atom labels, degree, and the distinguished imine roles. -/
private def mappings (m : RawMolecule) : List (Nat × List Nat) → List (Nat × Nat) → List (List (Nat × Nat))
  | [],assigned => [assigned]
  | (a,choices)::rest,assigned =>
    choices.flatMap fun b =>
      if assigned.all (fun (x,y) => b != y && m.bondOrder a x == m.bondOrder b y) then
        mappings m rest ((a,b)::assigned)
      else []

/-- Extend a heavy-atom permutation over the attached hydrogen atoms, matching
their full atom records. The finite graph check subsequently verifies every bond. -/
private def liftHeavy? (m : RawMolecule) (pairs : List (Nat × Nat)) : Option (Nat → Nat) := do
  let hyd := fun a => (m.writtenNeighbors a).filter (fun x => m.atomZAt x == 1)
  let hydrogenPairs ← pairs.mapM fun (a,b) => (hyd a).mapM fun x => do
    let same := fun y => m.atomAt? y == m.atomAt? x
    let index ← ((hyd a).filter same).idxOf? x
    let y ← ((hyd b).filter same)[index]?
    return (x,y)
  let assignment := pairs ++ hydrogenPairs.flatten
  return fun x => (assignment.lookup x).getD x

def graphExchanges (m : RawMolecule) (i n l r : Nat) : List (Nat → Nat) := Id.run do
  let heavy := (List.range m.atomCount).filter fun a => m.atomZAt a != 1
  let role := fun a => if a == i then 0 else if a == n then 1 else if a == l || a == r then 2 else 3
  let candidates := heavy.map fun a => (a,heavy.filter fun b => role a == role b &&
    m.atomAt? a == m.atomAt? b && (m.writtenNeighbors a).length == (m.writtenNeighbors b).length)
  let ordered := candidates.mergeSort fun a b => decide (a.2.length ≤ b.2.length)
  return (mappings m ordered []).filterMap fun pairs => do
    guard (pairs.any fun (a,b) => a != b)
    let f ← liftHeavy? m pairs
    guard (preserves m i n l r f)
    return f

/-- Collect actual disagreements in both copy projections before taking orbits. -/
def prepareWith? (m : RawMolecule) (i n l r : Nat) (gens : List (Nat → Nat)) : Option Partition := do
  let tree ← coreTree? m i [(i,n)]
  let inventory := fun chosen => do
    let v := RingCoreCopies.project (RingCoreCopies.joins [(i,n)]) (RingCoreCopies.joins chosen) tree
    let arms := (children v).filter fun t => !(source t).forcedLeaf && ((source t).atom == l || (source t).atom == r)
    return (← arms.mapM (disputed? m i v (m.atomCount+2))).flatten
  let paths := ((← inventory []) ++ (← inventory [(i,n)])).dedup
  partition? m i n l r gens paths

def prepare? (m : RawMolecule) (i n l r : Nat) :=
  prepareWith? m i n l r (graphExchanges m i n l r)

theorem prepare_laws {m i n l r part} (hit : prepare? m i n l r = some part) :
    (∀ b ∈ part.blocks, Connected part.generators b) ∧ (∀ b ∈ part.blocks, Stable part.generators b) := by
  unfold prepare? prepareWith? at hit
  iterate 3 obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  exact partition_laws hit

def raw? (m : RawMolecule) (i n l r : Nat) (g : Geometry) : Option Reading := do
  let part ← prepare? m i n l r
  consensus? part.blocks (readRaw? m i n l r g)

theorem raw_iff {m i n l r g k} : raw? m i n l r g = some k ↔
    ∃ part, prepare? m i n l r = some part ∧ ∀ pol, Covariant part.generators pol →
      readRaw? m i n l r g (restrictPolicy part.blocks.flatten pol) = some k := by
  unfold raw?
  constructor
  · intro hit
    obtain ⟨part,h,rest⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨part,h,(consensus_iff (prepare_laws h).1 (prepare_laws h).2).mp rest⟩
  · rintro ⟨part,h,rest⟩
    exact Option.bind_eq_some_iff.mpr ⟨part,h,(consensus_iff (prepare_laws h).1 (prepare_laws h).2).mpr rest⟩

/-- Joint bond and methine report using independent choices per path orbit. -/
def configuration? (m : RawMolecule) (cfg : SpatialConfiguration) (u v : Nat) : Option RingOximeLikePair.Report := do
  guard (cfg.positions.length == m.atomCount)
  let (i,n) := if m.atomZAt u == 7 then (v,u) else (u,v)
  let f ← compile? m i n (fun _ _ _ _ => some [])
  let g := fun j => cfg.positions[j]?
  let (a,b) ← raw? m i n f.first f.second g
  let x ← side? g i n f.first f.oxygen
  let y ← side? g i n f.second f.oxygen
  let cis ← pairing? x (-x) y (-y)
  let bond ← RingOximeLikePair.measuredBond? a b cis
  let atom ← RingDonorGeometry.stableHand? m g 0 (if cis then f.orders.besideFirst else f.orders.besideSecond)
  return ⟨f.center,bond,atom⟩

end TetraStereo.Engine.RingOximeClosureClasses
assert_kernel_only TetraStereo.Engine.RingOximeClosureClasses.partition_laws
assert_kernel_only TetraStereo.Engine.RingOximeClosureClasses.consensus_iff
assert_kernel_only TetraStereo.Engine.RingOximeClosureClasses.raw_iff
assert_kernel_only TetraStereo.Engine.RingOximeClosureClasses.configuration?
assert_kernel_only TetraStereo.Engine.RingOximeClosureClasses.policies_nodup
