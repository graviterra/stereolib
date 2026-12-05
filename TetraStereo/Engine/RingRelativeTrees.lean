import TetraStereo.Engine.RingRelativeDonor
import TetraStereo.Engine.RingDonorFrameBasis

/-! Relative observations on physical tetrahedra for arbitrary compiled donor
trees. A single component orientation applies at both ends and on every revisit. -/
namespace TetraStereo.Engine.RingRelativeTrees
open OneCenter RingAlkeneDonors RingDonorFrameBasis RingRelativeDonor
open LocalizedGenericMarkedRecalculation (Geometry readback? mirror)
open private RingDonorFrameBasis.canonical_perm RingDonorFrameBasis.canonical RingDonorFrameBasis.recover_correct from TetraStereo.Engine.RingDonorFrameBasis
open private RingAlkeneAuxiliary.Frame.expand from TetraStereo.Engine.RingAlkeneAuxiliary

/-- The distinguished key is an absolute reference. Measured directions are
relative to it, so simultaneously flipping every key has no effect. -/
abbrev Key := Option (List Nat)

def signedKey (rays : List Nat) : Key × Bool :=
  (some (RingDonorFrameBasis.canonical rays), RawMolecule.permutationIsEven (RingDonorFrameBasis.canonical rays) != RawMolecule.permutationIsEven rays)

def observe (a b : Key × Bool) (different : Bool) : Relation Key :=
  ⟨a.1,b.1,different ^^ a.2 ^^ b.2⟩

def frames : End → List (List Nat)
  | .ranked => []
  | .hands a b => [RingDonorFrameBasis.canonical a,RingDonorFrameBasis.canonical b]
  | .ordered a b => (a ++ b).map RingDonorFrameBasis.canonical
  | .donors d x y => basis d x y

/-- Outer none is a failed computation. Inner none is a successful tie. -/
def select (read : Hands) : End → Option (Option Bool)
  | .ranked => some (some true)
  | .hands a b => do
    let x ← read a
    let y ← read b
    return if x == y then none else some (x == .R)
  | .ordered a b => do
    let x::xs ← a.mapM read | none
    let y::ys ← b.mapM read | none
    return orderedFirst? x y xs ys
  | .donors d a b => do
    let k ← compareHands? d a b read
    return if k.score == 0 then none else some (k.score > 0)

private theorem select_coord (g : Geometry) (e : End) :
    (select (readback? g) e).join = e.first? g := by
  cases e with
  | ranked => rfl
  | hands a b =>
    cases ha : readback? g a <;> cases hb : readback? g b <;> simp [End.first?,select,ha,hb]
    split <;> simp_all
  | ordered a b =>
    cases ha : a.mapM (readback? g) with
    | none => simp [select,End.first?,ha]
    | some xs =>
      cases xs with
      | nil => simp [select,End.first?,ha]
      | cons x xs =>
        cases hb : b.mapM (readback? g) with
        | none => simp [select,End.first?,ha,hb]
        | some ys => cases ys <;> simp [select,End.first?,ha,hb]
  | donors d a b =>
    cases hr : compareHands? d a b (readback? g) with
    | none => simp [select,End.first?,compareTrees?,hr]
    | some v => by_cases z : v.score = 0 <;> simp [select,End.first?,compareTrees?,hr,z]

private theorem select_basis (e : End) (g : Geometry) (s : Hands)
    (valid : ∀ c ∈ frames e, c.length = 4 ∧ c.Nodup)
    (seen : ∀ c ∈ frames e, s c = readback? g c) :
    select (recover s) e = select (readback? g) e := by
  have entry (o : List Nat) (mem : RingDonorFrameBasis.canonical o ∈ frames e) : recover s o = readback? g o := by
    have perm := RingDonorFrameBasis.canonical_perm o
    have hv := valid _ mem
    rw [← RingDonorFrameBasis.recover_correct g o (perm.length_eq.symm.trans hv.1) (perm.nodup_iff.mp hv.2)]
    simp only [recover,seen _ mem]
  cases e with
  | ranked => rfl
  | hands a b => simp only [select,entry a (by simp [frames]),entry b (by simp [frames])]
  | ordered a b =>
    have same (xs : List (List Nat)) (inside : ∀ o ∈ xs, RingDonorFrameBasis.canonical o ∈ frames (.ordered a b)) :
        xs.mapM (recover s) = xs.mapM (readback? g) :=
      RingFrameTransport.mapM_congr_mem _ _ xs (fun o ho => entry o (inside o ho))
    simp only [select,same a (fun _ ho => List.mem_map_of_mem (List.mem_append_left _ ho)),
      same b (fun _ ho => List.mem_map_of_mem (List.mem_append_right _ ho))]
  | donors d a b =>
    have eqn := compare_from_basis d a b g s valid seen
    simp only [select,eqn,compareTrees?]

structure Plan where
  cis : Bool
  left : End
  right : End

def Plan.support (p : Plan) := (frames p.left ++ frames p.right).dedup

private def signOf (p : Plan) (h : Key → Bool) : Hands := fun c =>
  if c ∈ p.support then some (if h (some c) != h none then .R else .S) else none

private def paired (cis : Bool) (l r lm rm : Option (Option Bool)) : Option (Option StereoOutcome) := do
  return combine? (← l) (← r) (← lm) (← rm) (some cis)

def Plan.evaluate (p : Plan) (h : Key → Bool) : Option (Option StereoOutcome) :=
  let sign := signOf p h
  let direct := recover sign
  let reflected := recover (fun c => (sign c).map RS.swap)
  paired p.cis (select direct p.left) (select direct p.right)
    (select reflected p.left) (select reflected p.right)

private theorem paired_join (c : Bool) (l r x y : Option (Option Bool)) :
    (paired c l r x y).join = combine? l.join r.join x.join y.join (some c) := by
  rcases l with _|(_|_) <;> rcases r with _|(_|_) <;>
    rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> rfl

def Plan.Realized (p : Plan) (h : Key → Bool) (g : Geometry) :=
  ∀ c ∈ p.support, c.length = 4 ∧ c.Nodup ∧
    readback? g c = some (if h (some c) != h none then .R else .S)

/-- Read absolute hands against a common false reference from a geometry. -/
def coordinateModel (g : Geometry) : Key → Bool
  | none => false
  | some c => readback? g c == some .R

private theorem signed_geometry (g : Geometry) (o : List Nat) (v : RS)
    (four : o.length = 4) (nd : o.Nodup) (ok : readback? g o = some v) :
    (coordinateModel g (signedKey o).1 ^^ (signedKey o).2) = (v == .R) := by
  have eqn := (RingDonorFrameBasis.recover_correct g o four nd).trans ok
  simp only [recover] at eqn
  simp only [signedKey,coordinateModel]
  split at eqn
  · rename_i hp
    simp [hp,eqn]
  · rename_i hp
    cases hc : readback? g (RingDonorFrameBasis.canonical o) with
    | none => simp [hc] at eqn
    | some w =>
      cases h₁ : RawMolecule.permutationIsEven (RingDonorFrameBasis.canonical o) <;>
        cases h₂ : RawMolecule.permutationIsEven o <;> cases w <;> cases v <;>
        simp_all [RS.swap]

/-- A relation entered in two written neighbor orders is satisfied by the
coordinate model exactly when the measured hands have the stated relation. -/
theorem observation_geometry (g : Geometry) (a b : List Nat) (u v : RS) (d : Bool)
    (fa : a.length = 4) (na : a.Nodup) (ha : readback? g a = some u)
    (fb : b.length = 4) (nb : b.Nodup) (hb : readback? g b = some v) :
    Satisfies (coordinateModel g) (observe (signedKey a) (signedKey b) d) ↔ (u != v) = d := by
  have parity (x y p q : Bool) : ((x ^^ y) = (d ^^ p ^^ q)) ↔ ((x ^^ p) ^^ (y ^^ q)) = d := by
    cases x <;> cases y <;> cases p <;> cases q <;> cases d <;> decide
  unfold Satisfies observe
  rw [parity,signed_geometry g a u fa na ha,signed_geometry g b v fb nb hb]
  cases u <;> cases v <;> rfl

theorem coordinateModel_realized (p : Plan) (g : Geometry)
    (valid : ∀ c ∈ p.support, c.length = 4 ∧ c.Nodup ∧ (readback? g c).isSome) :
    p.Realized (coordinateModel g) g := by
  intro c hc
  obtain ⟨four,nd,h⟩ := valid _ hc
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
  exact ⟨four,nd,by cases v <;> simp [coordinateModel,hv]⟩

/-- Every coordinate realization of the model gives the production bond result.
The within-model mirror is used even when an absolute pin forbids its realization
as a second permissible assignment. -/
theorem evaluate_geometry (p : Plan) (h : Key → Bool) (g : Geometry) (f : RingAlkeneAuxiliary.Frame)
    (geom : p.Realized h g) (plane : f.measure g = some p.cis) :
    (p.evaluate h).join = (RingAlkeneAuxiliary.BondPlan.coupled f p.left p.right).outcome? g := by
  have lift (e : End) (inside : ∀ c ∈ frames e, c ∈ p.support) :
      (select (recover (signOf p h)) e).join = e.first? g ∧
      (select (recover (fun c => (signOf p h c).map RS.swap)) e).join = e.first? (mirror g) := by
    have valid (c) (hc : c ∈ frames e) := (geom c (inside c hc))
    have seen (c) (hc : c ∈ frames e) : signOf p h c = readback? g c := by
      simp [signOf,inside c hc,(valid c hc).2.2]
    have hv (c) (hc : c ∈ frames e) := And.intro (valid c hc).1 (valid c hc).2.1
    rw [select_basis e g _ hv seen,select_basis e (mirror g) _ hv (fun c hc => by
      simp only [seen c hc,LocalizedGenericMarkedRecalculation.readback_mirror])]
    exact ⟨select_coord ..,select_coord ..⟩
  have left := lift p.left (fun _ hc => by simp [Plan.support,hc])
  have right := lift p.right (fun _ hc => by simp [Plan.support,hc])
  simp only [Plan.evaluate,paired_join,left.1,right.1,left.2,right.2,RingAlkeneAuxiliary.BondPlan.outcome?,plane]

private theorem evaluate_congr (p : Plan) (h k : Key → Bool)
    (agree : ∀ c ∈ p.support, (h (some c) != h none) = (k (some c) != k none)) :
    p.evaluate h = p.evaluate k := by
  have eqn : (fun c => if c ∈ p.support then some (if h (some c) != h none then RS.R else .S) else none) =
      (fun c => if c ∈ p.support then some (if k (some c) != k none then RS.R else .S) else none) := by
    funext c
    by_cases hc : c ∈ p.support <;> simp [hc,agree]
  change signOf p h = signOf p k at eqn
  simp only [Plan.evaluate,eqn]

/-- Enumerate only distinct free component representatives reached by the
two ends. The component of the absolute reference has fixed gauge. -/
def free (p : Plan) (t : Table Key) :=
  ((p.support.map fun c => (t (some c)).1).filter (· != (t none).1)).dedup

def Plan.outcomes (p : Plan) (es : List (Relation Key)) : List (Option (Option StereoOutcome)) :=
  match compile es with
  | none => []
  | some t => ((free p t).sublists.map fun ones => p.evaluate (fun k => value ones.contains (t k))).dedup

theorem outcomes_exact (p : Plan) (es : List (Relation Key)) (v : Option (Option StereoOutcome)) :
    v ∈ p.outcomes es ↔ ∃ h, (∀ e ∈ es, Satisfies h e) ∧ p.evaluate h = v := by
  cases tab : compile es with
  | none =>
    simp only [Plan.outcomes,tab,List.not_mem_nil,false_iff,not_exists,not_and]
    intro h sat
    obtain ⟨_,bad,_⟩ := (compile_exact es h).mpr sat
    simp_all
  | some t =>
    simp only [Plan.outcomes,tab,List.mem_dedup,List.mem_map]
    constructor
    · rintro ⟨ones,_,rfl⟩
      exact ⟨_,(compile_exact es _).mp ⟨t,tab,ones.contains,fun _ => rfl⟩,rfl⟩
    · rintro ⟨h,sat,rfl⟩
      obtain ⟨t',ht,b,rep⟩ := (compile_exact es h).mpr sat
      have hh : t' = t := Option.some.inj (ht.symm.trans tab)
      subst t'
      let root := (t none).1
      let ones := (free p t).filter fun k => b k ^^ b root
      refine ⟨ones,List.mem_sublists.mpr (List.filter_sublist ..),evaluate_congr _ _ _ ?_⟩
      intro c hc
      have component (k : Key) (hk : k = root ∨ k ∈ free p t) :
          ones.contains k = (b k ^^ b root) := by
        rcases hk with rfl | mem
        · simp [ones,free,root]
        · cases hb : b k ^^ b root <;> simp [ones,mem,hb]
      have mc : (t (some c)).1 = root ∨ (t (some c)).1 ∈ free p t := by
        by_cases hr : (t (some c)).1 = root
        · exact .inl hr
        · exact .inr (by simp [free,hr,root] at *; exact ⟨c,hc,rfl⟩)
      rw [← rep (some c),← rep none]
      simp only [value,component _ mc,component (t none).1 (.inl rfl)]
      unfold root
      generalize b (t (some c)).1 = a
      generalize b (t none).1 = z
      cases a <;> cases z <;> cases (t (some c)).2 <;> cases (t none).2 <;> rfl

open RingAlkeneAuxiliary (BondPlan Readings SharedHandFrame)
open private RingRelativeDonor.face_lookup from TetraStereo.Engine.RingRelativeDonor

private def sharedEnd (s : SharedHandFrame) : End := .hands s.firstOrder s.secondOrder

private theorem shared_eq (s : SharedHandFrame) (g : Geometry) :
    (BondPlan.coupled s.rays (sharedEnd s) .ranked).outcome? g = (BondPlan.shared s).outcome? g := by
  simp only [BondPlan.outcome?,sharedEnd,End.first?,SharedHandFrame.outcome?,
    LocalizedGenericMarkedRecalculation.readback_mirror]
  rcases readback? g s.firstOrder with _|(_|_) <;> rcases readback? g s.secondOrder with _|(_|_) <;>
    rcases s.rays.measure g with _|(_|_) <;> rfl

def readPlan? (face : RingAlkeneAuxiliary.Frame → Option Bool) : BondPlan → Option Plan
  | .ordinary ez => some ⟨ez == .Z,.ranked,.ranked⟩
  | .shared s => return ⟨← face s.rays,sharedEnd s,.ranked⟩
  | .coupled f l r => return ⟨← face f,l,r⟩

def prepare? (m : RawMolecule) (rs : Readings) (i j : Nat) : Option Plan := do
  let bond ← RingAlkeneAuxiliary.bondPlan? m rs i j
  readPlan? (fun f => ((rs.flatMap fun (t,v) => RingAlkeneAuxiliary.Frame.expand t v).lookup f).join) bond

private theorem read_geometry (g : Geometry) (bp : BondPlan) (p : Plan) (model : Key → Bool)
    (geom : p.Realized model g) (face : RingAlkeneAuxiliary.Frame → Option Bool)
    (physical : ∀ f c, face f = some c → f.measure g = some c)
    (ok : readPlan? face bp = some p) : (p.evaluate model).join = bp.outcome? g := by
  cases bp with
  | ordinary ez =>
    simp only [readPlan?,Option.some.injEq] at ok
    subst p; cases ez <;> rfl
  | shared s =>
    cases hc : face s.rays with
    | none => simp [readPlan?,hc] at ok
    | some c =>
      simp [readPlan?,hc] at ok
      subst p
      exact (evaluate_geometry _ _ _ s.rays geom (physical _ _ hc)).trans (shared_eq s g)
  | coupled f l r =>
    cases hc : face f with
    | none => simp [readPlan?,hc] at ok
    | some c =>
      simp [readPlan?,hc] at ok
      subst p
      exact evaluate_geometry _ _ _ f geom (physical _ _ hc)

def fromSpecification? (m : RawMolecule) (rs : RingAlkeneAuxiliary.Readings) (i j : Nat)
    (es : List (Relation Key)) := do
  return (← prepare? m rs i j).outcomes es

theorem coordinate_member (p : Plan) (h : Key → Bool) (es : List (Relation Key))
    (g : Geometry) (f : RingAlkeneAuxiliary.Frame) (sat : ∀ e ∈ es, Satisfies h e)
    (geom : p.Realized h g) (plane : f.measure g = some p.cis) :
    ∃ v ∈ p.outcomes es, v.join = (RingAlkeneAuxiliary.BondPlan.coupled f p.left p.right).outcome? g :=
  ⟨_,(outcomes_exact ..).mpr ⟨h,sat,rfl⟩,evaluate_geometry p h g f geom plane⟩



theorem molecular_completion (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat)
    (p : Plan) (es : List (Relation Key)) (h : Key → Bool)
    (size : g.positions.length = m.atomCount)
    (ok : prepare? m ((RingAlkeneAuxiliary.frames m).map fun f => (f,f.measure (fun a => g.positions[a]?))) i j = some p)
    (sat : ∀ e ∈ es, Satisfies h e) (geom : p.Realized h (fun a => g.positions[a]?)) :
    ∃ v ∈ p.outcomes es, v.join = RingAlkeneAuxiliary.stereoFromRaw? m g i j := by
  let coord : Geometry := fun a => g.positions[a]?
  let rs := (RingAlkeneAuxiliary.frames m).map fun f => (f,f.measure coord)
  obtain ⟨bp,built,compiled⟩ := Option.bind_eq_some_iff.mp ok
  change RingAlkeneAuxiliary.bondPlan? m rs i j = some bp at built
  have agreement := read_geometry coord bp p h geom _ (fun _ _ => RingRelativeDonor.face_lookup _ _ _ _) compiled
  refine ⟨_,(outcomes_exact ..).mpr ⟨h,sat,rfl⟩,?_⟩
  simpa [RingAlkeneAuxiliary.stereoFromRaw?,size,rs,coord] using
    (show (p.evaluate h).join = (RingAlkeneAuxiliary.bondPlan? m rs i j).bind (fun b => b.outcome? coord) by
      simpa [built] using agreement)

end TetraStereo.Engine.RingRelativeTrees
assert_kernel_only TetraStereo.Engine.RingRelativeTrees.outcomes_exact
assert_kernel_only TetraStereo.Engine.RingRelativeTrees.evaluate_geometry
assert_kernel_only TetraStereo.Engine.RingRelativeTrees.coordinate_member
assert_kernel_only TetraStereo.Engine.RingRelativeTrees.molecular_completion
assert_kernel_only TetraStereo.Engine.RingRelativeTrees.observation_geometry
