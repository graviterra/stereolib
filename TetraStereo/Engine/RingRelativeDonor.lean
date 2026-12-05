import TetraStereo.Engine.RingAlkeneAuxiliary

/-! Recover an ordinary descriptor from relative tetrahedral configurations
without choosing an absolute hand for either connected component. -/
namespace TetraStereo.Engine.RingRelativeDonor
open OneCenter RingAlkeneAuxiliary
open LocalizedGenericMarkedRecalculation (Geometry readback?)

structure Relation (α : Type*) where
  left : α
  right : α
  different : Bool
  deriving Repr, DecidableEq

def Satisfies (h : α → Bool) (e : Relation α) : Prop :=
  (h e.left ^^ h e.right) = e.different

abbrev Table (α : Type*) := α → α × Bool

def value (base : α → Bool) (atSite : α × Bool) := base atSite.1 ^^ atSite.2

def Realizes (t : Table α) (h : α → Bool) : Prop :=
  ∃ base, ∀ i, value base (t i) = h i

private def move [DecidableEq α] (x y : α) (d : Bool) (s : α × Bool) :=
  if s.1 = x then (y,s.2 ^^ d) else s

private def learn [DecidableEq α] (t : Table α) (e : Relation α) : Option (Table α) :=
  let a := t e.left
  let b := t e.right
  let d := a.2 ^^ b.2 ^^ e.different
  if a.1 = b.1 ∧ d = true then none else some (move a.1 b.1 d ∘ t)

private theorem parity (a b p q d : Bool) :
    (((a ^^ p) ^^ (b ^^ q)) = d) ↔ (a ^^ b) = (p ^^ q ^^ d) := by decide +revert

private theorem move_value [DecidableEq α] (x y : α) (d : Bool) (base : α → Bool) (s : α × Bool) :
    value base (move x y d s) = value (fun i => if i = x then base y ^^ d else base i) s := by
  by_cases h : s.1 = x
  · simp [value,move,h]; generalize base y = b; cases b <;> cases s.2 <;> cases d <;> rfl
  · simp [value,move,h]

private theorem learn_exact [DecidableEq α] (t : Table α) (e : Relation α) (h : α → Bool) :
    (∃ u, learn t e = some u ∧ Realizes u h) ↔ Realizes t h ∧ Satisfies h e := by
  obtain ⟨x,p,hx⟩ : ∃ x p, (x,p) = t e.left := ⟨_,_,Prod.eta _⟩
  obtain ⟨y,q,hy⟩ : ∃ y q, (y,q) = t e.right := ⟨_,_,Prod.eta _⟩
  let d := p ^^ q ^^ e.different
  simp only [learn,← hx,← hy]
  change (∃ u, (if x = y ∧ d = true then none else some (move x y d ∘ t)) = some u ∧ Realizes u h) ↔ _
  by_cases bad : x = y ∧ d = true
  · simp only [if_pos bad,reduceCtorEq,false_and,exists_false,false_iff,not_and]
    rintro ⟨base,rep⟩ sat
    have l := rep e.left; have r := rep e.right
    rw [← hx] at l; rw [← hy] at r
    have impossible := (parity _ _ _ _ _).mp (show ((base x ^^ p) ^^ (base y ^^ q)) = e.different by
      simpa only [Satisfies,← l,← r,value] using sat)
    obtain ⟨rfl,bt⟩ := bad
    change (base x ^^ base x) = d at impossible
    simp_all
  · simp only [if_neg bad,Option.some.injEq,exists_eq_left']
    constructor
    · rintro ⟨base,rep⟩
      let old := fun i => if i = x then base y ^^ d else base i
      have valid (i) : value old (t i) = h i := by simpa [Function.comp,move_value,old] using rep i
      refine ⟨⟨old,valid⟩,?_⟩
      unfold Satisfies
      rw [← valid e.left,← valid e.right,← hx,← hy]
      apply (parity _ _ _ _ _).mpr
      change (old x ^^ old y) = d
      by_cases eq : y = x
      · subst y; have hd : d = false := by cases hd : d <;> simp_all
        simp [old,hd]
      · simp [old,eq,Bool.xor_comm]
    · rintro ⟨⟨base,rep⟩,sat⟩
      have l := rep e.left; have r := rep e.right
      rw [← hx] at l; rw [← hy] at r
      have link : (base x ^^ base y) = d := (parity _ _ _ _ _).mp (by
        simpa only [Satisfies,← l,← r,value] using sat)
      have atX : (base y ^^ d) = base x := by
        generalize base x = a at *; generalize base y = b at *
        cases a <;> cases b <;> simp_all
      refine ⟨base,fun i => ?_⟩
      rw [Function.comp_apply,move_value]
      convert rep i using 2
      funext j
      split <;> simp_all

/-- Each retained site carries a free component sign and its offset from it. -/
def compile [DecidableEq α] : List (Relation α) → Option (Table α)
  | [] => some fun i => (i,false)
  | e::es => do learn (← compile es) e

theorem compile_exact [DecidableEq α] (es : List (Relation α)) (h : α → Bool) :
    (∃ t, compile es = some t ∧ Realizes t h) ↔ ∀ e ∈ es, Satisfies h e := by
  induction es with
  | nil => simp [compile,Realizes,value]; exact ⟨h,fun _ => rfl⟩
  | cons e es ih =>
    simp only [compile,Option.bind_eq_bind,Option.bind_eq_some_iff,List.forall_mem_cons]
    constructor
    · rintro ⟨u,⟨t,ht,hu⟩,hh⟩
      obtain ⟨prev,sat⟩ := (learn_exact t e h).mp ⟨u,hu,hh⟩
      exact ⟨sat,ih.mp ⟨t,ht,prev⟩⟩
    · rintro ⟨sat,rest⟩
      obtain ⟨t,ht,prev⟩ := ih.mpr rest
      obtain ⟨u,hu,hh⟩ := (learn_exact t e h).mpr ⟨prev,sat⟩
      exact ⟨u,⟨t,ht,hu⟩,hh⟩

inductive Answer where
  | inconsistent | undetermined | forced (different : Bool)
  deriving Repr, DecidableEq

def query [DecidableEq α] (es : List (Relation α)) (a b : α) : Answer :=
  match compile es with
  | none => .inconsistent
  | some t => if (t a).1 = (t b).1 then .forced ((t a).2 ^^ (t b).2) else .undetermined

def Answer.allows : Answer → Bool → Prop
  | .inconsistent,_ => False
  | .undetermined,_ => True
  | .forced v,d => v = d

/-- Both outcomes have complete witnesses when undetermined. An inconsistent
network admits neither. The procedure never enumerates absolute assignments. -/
theorem query_exact [DecidableEq α] (es : List (Relation α)) (a b : α) (d : Bool) :
    (query es a b).allows d ↔ ∃ h, (∀ e ∈ es, Satisfies h e) ∧ (h a ^^ h b) = d := by
  cases ht : compile es with
  | none =>
    simp only [query,ht,Answer.allows,false_iff,not_exists,not_and]
    intro h sat
    obtain ⟨t,ok,_⟩ := (compile_exact es h).mpr sat
    simp [ht] at ok
  | some t =>
    have eval (base : α → Bool) : ∀ e ∈ es, Satisfies (fun i => value base (t i)) e :=
      (compile_exact es _).mp ⟨t,ht,base,fun _ => rfl⟩
    simp only [query,ht]
    by_cases same : (t a).1 = (t b).1
    · simp only [if_pos same,Answer.allows]
      constructor
      · intro h
        exact ⟨_,eval (fun _ => false),by simpa [value] using h⟩
      · rintro ⟨h,sat,v⟩
        obtain ⟨u,hu,base,rep⟩ := (compile_exact es h).mpr sat
        rw [ht] at hu
        cases hu
        rw [← rep a,← rep b] at v
        simpa [value,same,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm] using v
    · simp only [if_neg same,Answer.allows,true_iff]
      let base := fun i => if i = (t a).1 then d ^^ (t a).2 ^^ (t b).2 else false
      refine ⟨_,eval base,?_⟩
      simp [value,base,Ne.symm same,Bool.xor_left_comm,Bool.xor_comm]

structure Rays where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

def Rays.order (r : Rays) := [r.a,r.b,r.c,r.d]
def Rays.endPlan (r : Rays) : RingAlkeneDonors.End :=
  .hands r.order [r.b,r.a,r.c,r.d]

structure Binding where
  frame : RingAlkeneAuxiliary.Frame
  left : Rays
  right : Rays

def Binding.plan (b : Binding) : BondPlan := .coupled b.frame b.left.endPlan b.right.endPlan

def bind? (p : BondPlan) : Option {b : Binding // b.plan = p} := do
  let .coupled f (.hands [a,b,c,d] s) (.hands [w,x,y,z] t) := p | none
  let v : Binding := ⟨f,⟨a,b,c,d⟩,⟨w,x,y,z⟩⟩
  if ok : v.plan = .coupled f (.hands [a,b,c,d] s) (.hands [w,x,y,z] t) then return ⟨v,ok⟩ else none

def label (cis different : Bool) : DoubleBondStereo := if cis != different then .Z else .E



theorem binding_geometry (b : Binding) (g : Geometry) (cis : Bool) (l r : RS)
    (face : b.frame.measure g = some cis) (left : readback? g b.left.order = some l)
    (right : readback? g b.right.order = some r) :
    b.plan.outcome? g = some (.alkene (label cis (l != r))) := by
  have swapped (v : Rays) (s : RS) (hv : readback? g v.order = some s) :
      readback? g [v.b,v.a,v.c,v.d] = some s.swap := by
    rw [LocalizedMarkedTerminalGaugeSwap.readback_swap12]
    change (readback? g v.order).map RS.swap = _
    simp [hv]
  have ls := swapped _ _ left
  have rs := swapped _ _ right
  cases l <;> cases r <;> cases cis <;>
    simp [Binding.plan,BondPlan.outcome?,Rays.endPlan,RingAlkeneDonors.End.first?,
      LocalizedGenericMarkedRecalculation.readback_mirror,left,right,ls,rs,face,
      RingAlkeneDonors.combine?,RingMonoalkeneReport.Exocyclic.pairedOutcome?,RS.swap,label] <;> rfl

inductive Verdict where
  | inconsistent | undetermined | assigned (ez : DoubleBondStereo)
  deriving DecidableEq, Repr

def Binding.read (b : Binding) (es : List (Relation Rays)) (cis : Bool) : Verdict :=
  match query es b.left b.right with
  | .inconsistent => .inconsistent
  | .undetermined => .undetermined
  | .forced d => .assigned (label cis d)



theorem read_sound (b : Binding) (es : List (Relation Rays)) (g : Geometry) (cis : Bool)
    (h : Rays → Bool) (sat : ∀ e ∈ es, Satisfies h e)
    (face : b.frame.measure g = some cis)
    (l r : RS) (hl : readback? g b.left.order = some l) (hr : readback? g b.right.order = some r)
    (vl : h b.left = (l == .R)) (vr : h b.right = (r == .R)) (ez : DoubleBondStereo)
    (ok : b.read es cis = .assigned ez) : b.plan.outcome? g = some (.alkene ez) := by
  have permit := (query_exact es b.left b.right (h b.left ^^ h b.right)).mpr ⟨h,sat,rfl⟩
  cases q : query es b.left b.right with
  | inconsistent | undetermined => simp [Binding.read,q] at ok
  | forced d =>
    rw [q] at permit
    change d = (h b.left ^^ h b.right) at permit
    simp only [Binding.read,q,Verdict.assigned.injEq] at ok
    rw [binding_geometry b g cis l r face hl hr,← ok,permit,vl,vr]
    cases l <;> cases r <;> rfl

/-- Build the two ordered donor frames from the molecular graph and its
observed planar pairings. Donor coordinates are not used in this step. -/
def prepare? (m : RawMolecule) (g : Geometry) (i j : Nat) : Option (Binding × Bool) := do
  let p ← bondPlan? m ((frames m).map fun f => (f,f.measure g)) i j
  let b ← bind? p
  return (b.val,← b.val.frame.measure g)

def fromRelative? (m : RawMolecule) (g : Geometry) (i j : Nat)
    (es : List (Relation Rays)) : Option Verdict := do
  let (b,cis) ← prepare? m g i j
  return b.read es cis

theorem prepared {m g i j b cis} (ok : prepare? m g i j = some (b,cis)) :
    bondPlan? m ((frames m).map fun f => (f,f.measure g)) i j = some b.plan ∧
    b.frame.measure g = some cis := by
  simp only [prepare?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨p,hp,v,_,c,hc,hb,rfl⟩ := ok
  exact ⟨by rw [hp,← hb,v.property],by simpa only [hb] using hc⟩

/-- Any completion preserving the planar readouts and realizing the supplied
relative signs gives the same descriptor at the raw coordinate entry point. -/
theorem coordinate_completion {m g i j b cis} (ok : prepare? m g i j = some (b,cis))
    (cfg : SpatialConfiguration) (size : cfg.positions.length = m.atomCount)
    (es : List (Relation Rays)) (h : Rays → Bool) (sat : ∀ e ∈ es, Satisfies h e)
    (same : ∀ f ∈ frames m, f.measure (fun v => cfg.positions[v]?) = f.measure g)
    (face : b.frame.measure (fun v => cfg.positions[v]?) = some cis)
    (l r : RS) (hl : readback? (fun v => cfg.positions[v]?) b.left.order = some l)
    (hr : readback? (fun v => cfg.positions[v]?) b.right.order = some r)
    (vl : h b.left = (l == .R)) (vr : h b.right = (r == .R))
    (v : DoubleBondStereo) (answer : fromRelative? m g i j es = some (.assigned v)) :
    stereoFromRaw? m cfg i j = some (.alkene v) := by
  have plan := (prepared ok).1
  have eq := List.map_congr_left (fun f hf => congrArg (Prod.mk f) (same f hf))
  have assigned : b.read es cis = .assigned v := by simpa [fromRelative?,ok] using answer
  simpa [stereoFromRaw?,size,eq,plan] using read_sound b es _ cis h sat face l r hl hr vl vr v assigned

open private RingAlkeneAuxiliary.Frame.expand RingAlkeneAuxiliary.Frame.orientations from
  TetraStereo.Engine.RingAlkeneAuxiliary

/-- Coordinate-free entry point. The caller supplies one oriented face per
written alkene and relative hands in the physical ligand orders. -/
def prepareSpecification? (m : RawMolecule) (rs : Readings) (i j : Nat) : Option (Binding × Bool) := do
  let b ← bind? (← bondPlan? m rs i j)
  let allFaces := rs.flatMap fun (f,v) => RingAlkeneAuxiliary.Frame.expand f v
  let cis ← (allFaces.lookup b.val.frame).join
  return (b.val,cis)

def fromSpecification? (m : RawMolecule) (rs : Readings) (i j : Nat)
    (es : List (Relation Rays)) : Option Verdict := do
  let (b,cis) ← prepareSpecification? m rs i j
  return b.read es cis

private theorem face_lookup (fs : List RingAlkeneAuxiliary.Frame) (g : Geometry)
    (f : RingAlkeneAuxiliary.Frame) (c : Bool)
    (ok : (((fs.map fun v => (v,v.measure g)).flatMap fun (v,x) => RingAlkeneAuxiliary.Frame.expand v x).lookup f).join = some c) :
    f.measure g = some c := by
  have graph : ((fs.map fun v => (v,v.measure g)).flatMap fun (v,x) => RingAlkeneAuxiliary.Frame.expand v x) =
      (fs.flatMap fun v => RingAlkeneAuxiliary.Frame.orientations v).map fun v => (v,v.measure g) := by
    simp [List.flatMap_map,List.map_flatMap,RingAlkeneAuxiliary.Frame.expand_measure]
  rw [graph] at ok
  by_cases member : f ∈ fs.flatMap fun v => RingAlkeneAuxiliary.Frame.orientations v
  · simpa [List.lookup_graph (fun v : RingAlkeneAuxiliary.Frame => v.measure g) member] using ok
  · have absent : (((fs.flatMap fun v => RingAlkeneAuxiliary.Frame.orientations v).map fun v => (v,v.measure g)).lookup f) = none :=
      List.lookup_eq_none_iff.mpr (by
        intro z hz
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
        simpa using (show f ≠ a from fun e => member (e ▸ ha)))
    simp [absent] at ok

theorem specification_agrees {m g i j b cis}
    (ok : prepareSpecification? m ((frames m).map fun f => (f,f.measure g)) i j = some (b,cis)) :
    prepare? m g i j = some (b,cis) := by
  simp only [prepareSpecification?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨p,hp,v,hv,c,hc,rfl,rfl⟩ := ok
  simp [prepare?,hp,hv,face_lookup _ _ _ _ hc]

end TetraStereo.Engine.RingRelativeDonor

assert_kernel_only TetraStereo.Engine.RingRelativeDonor.compile_exact
assert_kernel_only TetraStereo.Engine.RingRelativeDonor.query_exact
assert_kernel_only TetraStereo.Engine.RingRelativeDonor.read_sound
assert_kernel_only TetraStereo.Engine.RingRelativeDonor.coordinate_completion
assert_kernel_only TetraStereo.Engine.RingRelativeDonor.specification_agrees
