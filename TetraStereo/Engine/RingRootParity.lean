import TetraStereo.Engine.RingRelativeTrees
import TetraStereo.Engine.RingRelativeOrdered

/-! Detect an affine change of bond descriptor between two compiled ring paths
and decide its value from relative donor observations. -/
namespace TetraStereo.Engine.RingRootParity
open OneCenter RingRelativeDonor RingRelativeTrees

def parity (h : α → Bool) : List α → Bool
  | [] => false
  | a::rest => h a ^^ parity h rest

private theorem parity_xor (h k : α → Bool) (xs : List α) :
    parity (fun i => h i ^^ k i) xs = (parity h xs ^^ parity k xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [parity,ih,Bool.xor_left_comm]

private theorem parity_map (f : α → β) (h : β → Bool) (xs : List α) :
    parity h (xs.map f) = parity (h ∘ f) xs := by induction xs <;> simp [parity, *]

private theorem parity_congr (h k : α → Bool) (xs : List α) (agree : ∀ i ∈ xs, h i = k i) :
    parity h xs = parity k xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [parity,agree i (by simp),ih (fun j hj => agree j (by simp [hj]))]

private def toggle [DecidableEq α] (a : α) (xs : List α) := if a ∈ xs then xs.erase a else a::xs

private def odds [DecidableEq α] : List α → List α
  | [] => []
  | a::xs => toggle a (odds xs)

private theorem erase_bit [DecidableEq α] (h : α → Bool) (a : α) (xs : List α) (mem : a ∈ xs) :
    parity h (xs.erase a) = (h a ^^ parity h xs) := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    by_cases eqn : b = a
    · subst b; simp [parity]
    · have tail := (List.mem_cons.mp mem).resolve_left (Ne.symm eqn)
      rw [List.erase_cons_tail (by simpa using eqn : ¬ (b == a) = true)]
      simp [parity,ih tail,Bool.xor_left_comm]

private theorem odds_spec [DecidableEq α] (xs : List α) :
    (odds xs).Nodup ∧ ∀ h : α → Bool, parity h (odds xs) = parity h xs := by
  induction xs with
  | nil => simp [odds]
  | cons a xs ih =>
    simp only [odds,toggle]
    split
    next mem => exact ⟨ih.1.erase _,fun h => by rw [erase_bit _ _ _ mem,ih.2,parity]⟩
    next absent => exact ⟨List.nodup_cons.mpr ⟨absent,ih.1⟩,fun h => by simp [parity,ih.2]⟩

private theorem all_false (xs : List α) : parity (fun _ => false) xs = false := by
  induction xs <;> simp [parity, *]

/-- Pairs of occurrences of the same component cancel. Any surviving
component can be inverted independently to realize either answer. -/
def query [DecidableEq α] (es : List (Relation α)) (xs : List α) (offset : Bool) : Answer :=
  match compile es with
  | none => .inconsistent
  | some t =>
    if (odds (xs.map fun i => (t i).1)).isEmpty then .forced (offset ^^ parity (fun i => (t i).2) xs)
    else .undetermined

theorem query_exact [DecidableEq α] (es : List (Relation α)) (xs : List α) (offset d : Bool) :
    (query es xs offset).allows d ↔ ∃ h, (∀ e ∈ es, Satisfies h e) ∧ (offset ^^ parity h xs) = d := by
  cases tab : compile es with
  | none =>
    simp only [query,tab,Answer.allows,false_iff,not_exists,not_and]
    intro h sat
    obtain ⟨_,bad,_⟩ := (compile_exact es h).mpr sat
    simp_all
  | some t =>
    let reps := xs.map fun i => (t i).1
    have spec (b : α → Bool) : parity (fun i => value b (t i)) xs =
        (parity b (odds reps) ^^ parity (fun i => (t i).2) xs) := by
      rw [(odds_spec reps).2,parity_map]
      exact parity_xor ..
    have sat (b : α → Bool) : ∀ e ∈ es, Satisfies (fun i => value b (t i)) e :=
      (compile_exact es _).mp ⟨t,tab,b,fun _ => rfl⟩
    cases eqn : odds reps with
    | nil =>
      have empty : (odds (xs.map fun i => (t i).1)).isEmpty = true := by change (odds reps).isEmpty = _; rw [eqn]; rfl
      simp only [query,tab,empty,if_true,Answer.allows]
      constructor
      · intro target
        exact ⟨_,sat (fun _ => false),by simpa [spec,eqn,parity] using target⟩
      · rintro ⟨h,sh,target⟩
        obtain ⟨u,hu,b,rep⟩ := (compile_exact es h).mpr sh
        rw [tab] at hu; cases hu
        rw [← funext rep] at target
        simpa [spec,eqn,parity] using target
    | cons a rest =>
      have nonempty : (odds (xs.map fun i => (t i).1)).isEmpty = false := by change (odds reps).isEmpty = _; rw [eqn]; rfl
      simp only [query,tab,nonempty,Bool.false_eq_true,if_false,Answer.allows,true_iff]
      have nd := (odds_spec reps).1
      rw [eqn,List.nodup_cons] at nd
      let bit := d ^^ offset ^^ parity (fun i => (t i).2) xs
      let b := fun i => if i = a then bit else false
      have tail : parity b rest = false := (parity_congr b (fun _ => false) rest (fun i hi => by
        have ne : i ≠ a := fun e => nd.1 (e ▸ hi)
        simp [b,ne])).trans (all_false _)
      refine ⟨_,sat b,?_⟩
      rw [spec,eqn,parity,tail]
      simp [b,bit,Bool.xor_left_comm,Bool.xor_comm]

abbrev Quartet := List Nat
abbrev Model := Key → Bool

structure Comparison where
  first : Plan
  second : Plan

def Comparison.support (w : Comparison) := (w.first.support ++ w.second.support).dedup

/-- Include changes of assignment status as well as changes of descriptor. -/
def Comparison.differs (w : Comparison) (h : Model) := (w.first.evaluate h).join != (w.second.evaluate h).join

open private RingRelativeTrees.evaluate_congr from TetraStereo.Engine.RingRelativeTrees

private theorem differs_congr (w : Comparison) (h k : Model)
    (eqn : ∀ c ∈ w.support, (h (some c) != h none) = (k (some c) != k none)) :
    w.differs h = w.differs k := by
  simp only [Comparison.differs,RingRelativeTrees.evaluate_congr w.first h k
    (fun c hc => eqn c (by simp [Comparison.support,hc])),RingRelativeTrees.evaluate_congr w.second h k
    (fun c hc => eqn c (by simp [Comparison.support,hc]))]

private def model (active : List Quartet) : Model
  | none => false
  | some c => active.contains c

structure Law where
  offset : Bool
  sites : List Quartet
  deriving Repr

def Law.value (law : Law) (h : Model) :=
  law.offset ^^ parity (fun c => h (some c) != h none) law.sites

/-- Single flips give the only possible affine coefficients. Verify the
candidate on the entire joint support before using it. -/
def discover? (w : Comparison) : Option Law := do
  let initial := w.differs (model [])
  let sites := w.support.filter fun c => w.differs (model [c]) != initial
  let law := Law.mk initial sites
  guard (w.support.sublists.all fun s => w.differs (model s) == law.value (model s))
  return law

theorem discover_sound (w : Comparison) (law : Law) (ok : discover? w = some law) (h : Model) :
    w.differs h = law.value h := by
  unfold discover? at ok
  dsimp only at ok
  by_cases every : w.support.sublists.all (fun s => w.differs (model s) ==
    (Law.mk (w.differs (model [])) (w.support.filter fun c => w.differs (model [c]) != w.differs (model []))).value (model s))
  · simp [every] at ok
    subst law
    let s := w.support.filter fun c => h (some c) != h none
    have same (c : Quartet) (hc : c ∈ w.support) :
        (model s (some c) != model s none) = (h (some c) != h none) := by
      cases hl : h (some c) <;> cases hr : h none <;> simp [model,s,hc,hl,hr]
    have check := List.all_eq_true.mp every s (List.mem_sublists.mpr (List.filter_sublist ..))
    rw [← differs_congr w (model s) h same,beq_iff_eq.mp check]
    unfold Law.value
    rw [parity_congr _ _ _ (fun c hc => same c (List.mem_filter.mp hc).1)]
  · simp [every] at ok

/-- Each physical bit is relative to the common anchor. -/
def Law.keys (law : Law) : List Key := law.sites.flatMap fun c => [some c,none]

private theorem keys_value (xs : List Quartet) (h : Model) :
    parity h (xs.flatMap fun c => [some c,none]) = parity (fun c => h (some c) != h none) xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,parity,ih]
    generalize h (some c) = a; generalize h none = b
    cases a <;> cases b <;> simp

theorem disagreement_exact (w : Comparison) (law : Law) (ok : discover? w = some law)
    (es : List (Relation Key)) (d : Bool) :
    (query es law.keys law.offset).allows d ↔
      ∃ h, (∀ e ∈ es, Satisfies h e) ∧ w.differs h = d := by
  rw [query_exact]
  simp only [discover_sound w law ok,Law.value,Law.keys,keys_value]

/-- A proposed relative observation uses the physical order supplied at
each end. The common absolute reference is also an allowed endpoint. -/
abbrev Pair := (Key × Bool) × (Key × Bool)

def pairBit (h : Model) (p : Pair) :=
  (h p.1.1 ^^ p.1.2) ^^ (h p.2.1 ^^ p.2.2)

private theorem pairBit_iff (h : Model) (p : Pair) (b : Bool) :
    Satisfies h (observe p.1 p.2 b) ↔ pairBit h p = b := by
  simp only [Satisfies,observe,pairBit]
  generalize h p.1.1 = x; generalize h p.2.1 = y
  cases x <;> cases y <;> cases p.1.2 <;> cases p.2.2 <;> cases b <;> decide

def signature (ps : List Pair) (h : Model) := ps.map (pairBit h)

private def supportWith (w : Comparison) (ps : List Pair) :=
  (w.support ++ ps.flatMap (fun p => p.1.1.toList ++ p.2.1.toList)).dedup

/-- All attainable relative patterns with the difference on the SAME model. -/
def observations (w : Comparison) (ps : List Pair) :=
  ((supportWith w ps).sublists.map fun s => (signature ps (model s),w.differs (model s))).dedup

theorem observations_exact (w : Comparison) (ps : List Pair) (bs : List Bool) (d : Bool) :
    (bs,d) ∈ observations w ps ↔ ∃ h, signature ps h = bs ∧ w.differs h = d := by
  simp only [observations,List.mem_dedup,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨s,_,same⟩; exact ⟨model s,same⟩
  · rintro ⟨h,rfl,rfl⟩
    let support := supportWith w ps
    let s := support.filter fun c => h (some c) != h none
    have onKey (q : Key) (found : ∀ c ∈ q.toList, c ∈ support) :
        model s q = (h q ^^ h none) := by
      cases q with
      | none => simp [model]
      | some c =>
        have hc := found c (by simp)
        cases hx : h (some c) <;> cases hy : h none <;> simp [model,s,hc,hx,hy]
    refine ⟨s,List.mem_sublists.mpr (List.filter_sublist ..),?_,?_⟩
    · apply List.map_congr_left
      intro p hp
      have inside (c) (hc : c ∈ p.1.1.toList ++ p.2.1.toList) : c ∈ support := by
        simp only [support,supportWith,List.mem_dedup,List.mem_append,List.mem_flatMap]
        exact .inr ⟨p,hp,List.mem_append.mp hc⟩
      simp only [pairBit,onKey p.1.1 (fun c hc => inside c (List.mem_append_left _ hc)),
        onKey p.2.1 (fun c hc => inside c (List.mem_append_right _ hc))]
      generalize h p.1.1 = x; generalize h p.2.1 = y; generalize h none = z
      cases x <;> cases y <;> cases z <;> cases p.1.2 <;> cases p.2.2 <;> rfl
    · apply differs_congr
      intro c hc
      have found : c ∈ support := by simp [support,supportWith,hc]
      have eqn := onKey (some c) (by simpa using found)
      rw [eqn]
      change ((h (some c) ^^ h none) != false) = _
      cases h (some c) <;> cases h none <;> rfl

abbrev Rows := List (List Bool × Bool)

/-- Accept the compressed table only when the proposed relative observations
determine the change for every assignment of the remaining absolute signs. -/
def quotient? (w : Comparison) (ps : List Pair) : Option Rows :=
  let rows := observations w ps
  if rows.all (fun (s,d) => !(rows.contains (s,!d))) then some rows else none

theorem quotient_exact (w : Comparison) (ps : List Pair) (rows : Rows)
    (ok : quotient? w ps = some rows) (h : Model) (d : Bool) :
    (signature ps h,d) ∈ rows ↔ w.differs h = d := by
  unfold quotient? at ok
  dsimp only at ok
  split at ok
  next unique =>
    cases Option.some.inj ok
    have actual := (observations_exact w ps _ _).mpr ⟨h,rfl,rfl⟩
    constructor
    · intro mem
      have only := List.all_eq_true.mp unique _ mem
      cases hd : w.differs h <;> cases d <;> simp_all
    · rintro rfl; exact actual
  next => contradiction

/-- Failure supplies two complete physical sign models that agree on
every proposed relative observation and differ on the route decision. -/
theorem quotient_fails_iff (w : Comparison) (ps : List Pair) :
    quotient? w ps = none ↔ ∃ h k, signature ps h = signature ps k ∧ w.differs h ≠ w.differs k := by
  constructor
  · intro no
    unfold quotient? at no
    dsimp only at no
    split at no
    next => contradiction
    next bad =>
      simp only [List.all_eq_true,Prod.forall,Bool.not_eq_true,not_forall] at bad
      obtain ⟨bs,d,one,two⟩ := bad
      obtain ⟨h,hs,hd⟩ := (observations_exact w ps bs d).mp one
      obtain ⟨k,ks,kd⟩ := (observations_exact w ps bs (!d)).mp (by simpa using two)
      exact ⟨h,k,hs.trans ks.symm,by rw [hd,kd]; cases d <;> decide⟩
  · rintro ⟨h,k,same,diff⟩
    cases ok : quotient? w ps with
    | none => rfl
    | some rows =>
      have mem := (quotient_exact w ps rows ok h _).mpr rfl
      rw [same] at mem
      exact False.elim (diff ((quotient_exact w ps rows ok k _).mp mem).symm)

/-- A complete set always exists: one observation against the common
reference for every distinct physical quartet on either route. -/
def fullPairs (w : Comparison) : List Pair := w.support.map fun c => ((some c,false),(none,false))

theorem full_suffices (w : Comparison) : (quotient? w (fullPairs w)).isSome := by
  cases ok : quotient? w (fullPairs w) with
  | some _ => rfl
  | none =>
    obtain ⟨h,k,same,diff⟩ := (quotient_fails_iff w _).mp ok
    exfalso
    apply diff
    apply differs_congr
    intro c hc
    have point := List.map_inj_left.mp same ((some c,false),(none,false))
      (List.mem_map_of_mem (f := fun z : Quartet => ((some z,false),(none,false))) hc)
    simp only [pairBit,Bool.xor_false] at point
    cases ha : h (some c) <;> cases hb : h none <;> cases ka : k (some c) <;> cases kb : k none <;> simp_all

private def links (ps : List Pair) (bs : List Bool) :=
  ps.zipWith (fun p b => observe p.1 p.2 b) bs

private theorem links_iff (h : Model) (ps : List Pair) (bs : List Bool) (len : ps.length = bs.length) :
    (∀ e ∈ links ps bs, Satisfies h e) ↔ signature ps h = bs := by
  induction ps generalizing bs with
  | nil => cases bs <;> simp_all [signature,links]
  | cons p ps ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      change (∀ e ∈ observe p.1 p.2 b :: links ps bs, Satisfies h e) ↔
        pairBit h p :: signature ps h = b :: bs
      simp only [List.forall_mem_cons,List.cons.injEq,pairBit_iff,ih bs len]

private theorem feasible (es : List (Relation Key)) :
    (compile es).isSome = true ↔ ∃ h, ∀ e ∈ es, Satisfies h e := by
  constructor
  · intro ok
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨_,(compile_exact es _).mp ⟨t,ht,(fun _ => false),fun _ => rfl⟩⟩
  · rintro ⟨h,sat⟩
    obtain ⟨t,ht,_⟩ := (compile_exact es h).mpr sat
    simp [ht]

def allowed (rows : Rows) (ps : List Pair) (es : List (Relation Key)) (d : Bool) : Bool :=
  rows.any fun (bs,v) => v == d && (compile (es ++ links ps bs)).isSome

theorem allowed_exact (w : Comparison) (ps : List Pair) (rows : Rows)
    (ok : quotient? w ps = some rows) (es : List (Relation Key)) (d : Bool) :
    allowed rows ps es d = true ↔ ∃ h, (∀ e ∈ es, Satisfies h e) ∧ w.differs h = d := by
  have incl : rows = observations w ps := by
    unfold quotient? at ok; dsimp only at ok; split at ok <;> simp_all
  simp only [allowed,List.any_eq_true,Prod.exists,Bool.and_eq_true,beq_iff_eq,feasible,List.forall_mem_append]
  constructor
  · rintro ⟨bs,_,mem,rfl,h,sh,lh⟩
    obtain ⟨g,hg,_⟩ := (observations_exact w ps _ _).mp (incl ▸ mem)
    have len := congrArg List.length hg
    simp only [signature,List.length_map] at len
    have same := (links_iff h ps bs len).mp lh
    exact ⟨h,sh,(quotient_exact w ps rows ok h _).mp (same ▸ mem)⟩
  · rintro ⟨h,sh,rfl⟩
    exact ⟨_,_,(quotient_exact w ps rows ok h _).mpr rfl,rfl,h,sh,
      (links_iff h ps _ (by simp [signature])).mpr rfl⟩

/-- One aligned priority position in each arm. Changing route exchanges
the local tetrahedral order on both arms at this position exactly when
"reversed" is true. It may differ at every position. -/
structure Position where
  left : Bool
  right : Bool
  reversed : Bool

private def Position.hands (pos : Position) (changed : Bool) :=
  let flip := changed && pos.reversed
  (pos.left ^^ flip,pos.right ^^ flip)

/-- A tied prefix is traversed without knowing either absolute hand. At
a first difference, only changes of orientation relative to the reference
matter. At a complete Rule 4b tie the reference orientation decides Rule 5. -/
def displacement (different referenceFlip : Bool) : List Position → Option Bool
  | [] => if different then some referenceFlip else none
  | p::ps => if (p.left != p.right) == different then displacement different referenceFlip ps
    else some (referenceFlip != p.reversed)

private def winners (ref : Position) (xs : List Position) (changed : Bool) :=
  let (l,r) := ref.hands changed
  RingRelativeOrdered.choose false l r (xs.map fun p : Position => Position.hands p changed)

def Shift : Option Bool → RingRelativeOrdered.Selection → RingRelativeOrdered.Selection → Prop
  | none,x,y => x = none ∧ y = none
  | some k,x,y => ∃ a b, x = some (a,b) ∧ y = some (a ^^ k,b ^^ k)

/-- An arbitrary common position-wise change of local ray orders has an
exact effect on both the direct and reflected senior ligand. No bound on
word length and no independence assumption on repeated donors. -/
theorem ordered_displacement (ref : Position) (xs : List Position) :
    Shift (displacement (ref.left != ref.right) ref.reversed xs)
      (winners ref xs false) (winners ref xs true) := by
  obtain ⟨l,r,v⟩ := ref
  induction xs with
  | nil =>
    cases l <;> cases r <;> cases v <;> first | exact ⟨rfl,rfl⟩ | exact ⟨_,_,rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨x,y,f⟩ := p
    cases l <;> cases r <;> cases v <;> cases x <;> cases y <;> cases f <;>
      first | exact ih | exact ⟨_,_,rfl,rfl⟩

/-- The two circular routes disagree on the planar descriptor exactly when
one end exchanges winners. If either comparison ties, both routes tie. -/
theorem two_ends_disagree (l r : Position) (ls rs : List Position) (cis : Bool) :
    (RingRelativeOrdered.combine cis (winners l ls false) (winners r rs false) !=
      RingRelativeOrdered.combine cis (winners l ls true) (winners r rs true)) =
    (match displacement (l.left != l.right) l.reversed ls,
           displacement (r.left != r.right) r.reversed rs with
     | some a,some b => a != b
     | _,_ => false) := by
  have hl := ordered_displacement l ls
  have hr := ordered_displacement r rs
  cases dl : displacement (l.left != l.right) l.reversed ls with
  | none =>
    rw [dl] at hl
    obtain ⟨x,y⟩ := hl
    rw [x,y]; rfl
  | some a =>
    rw [dl] at hl
    obtain ⟨x,y,h0,h1⟩ := hl
    cases dr : displacement (r.left != r.right) r.reversed rs with
    | none =>
      rw [dr] at hr
      obtain ⟨z,w⟩ := hr
      rw [h0,h1,z,w]; rfl
    | some b =>
      rw [dr] at hr
      obtain ⟨z,w,r0,r1⟩ := hr
      rw [h0,h1,r0,r1]
      cases a <;> cases b <;> cases x <;> cases y <;> cases z <;> cases w <;> cases cis <;> rfl

open RingDonorRoutes (Reading)
open LocalizedGenericMarkedRecalculation (Geometry readback?)
open private RingDonorRoutes.donors? from TetraStereo.Engine.RingDonorRoutes

structure Endpoint where
  a : Nat
  b : Nat
  comparison : RingAlkeneDonors.End

/-- Compile exactly the same earlier-rule decision or pair of donor trees as
the route comparator, and keep the physical order in which to read the face. -/
def endpoint? (m : RawMolecule) (read : Reading) (p q : Nat) (past : List Nat) : Option Endpoint := do
  if let some r := RingRule3Routes.rank? m read p q past then return ⟨r.senior,r.junior,.ranked⟩
  let (a,b,x,y) ← RingDonorRoutes.donors? m read p q past
  return ⟨a,b,.donors (m.atomCount+2) x y⟩

theorem endpoint_senior (m : RawMolecule) (read : Reading) (p q : Nat) (past : List Nat)
    (e : Endpoint) (ok : endpoint? m read p q past = some e) (g : Geometry) :
    (e.comparison.first? g).map (fun first => if first then e.a else e.b) =
      (RingDonorRoutes.compare? m read (readback? g) p q past).bind RingDonorRoutes.Outcome.senior? := by
  cases earlier : RingRule3Routes.rank? m read p q past with
  | some r =>
    simp [endpoint?,earlier] at ok
    subst e; simp [RingDonorRoutes.compare?,earlier,RingAlkeneDonors.End.first?,RingDonorRoutes.Outcome.senior?]
  | none =>
    cases trees : RingDonorRoutes.donors? m read p q past with
    | none => simp [endpoint?,earlier,trees] at ok
    | some bundle =>
      obtain ⟨a,b,x,y⟩ := bundle
      simp [endpoint?,earlier,trees] at ok
      subst e
      cases score : RingAlkeneDonors.compareHands? (m.atomCount+2) x y (readback? g) with
      | none => simp [RingDonorRoutes.compare?,earlier,trees,RingAlkeneDonors.End.first?,RingAlkeneDonors.compareTrees?,score]
      | some res =>
        rcases lt_trichotomy res.score 0 with neg|zero|pos
        · simp [RingDonorRoutes.compare?,earlier,trees,RingAlkeneDonors.End.first?,RingAlkeneDonors.compareTrees?,score,
            RingDonorRoutes.Outcome.senior?,neg,ne_of_lt neg,not_lt_of_gt neg]
        · simp [RingDonorRoutes.compare?,earlier,trees,RingAlkeneDonors.End.first?,RingAlkeneDonors.compareTrees?,score,
            RingDonorRoutes.Outcome.senior?,zero]
        · simp [RingDonorRoutes.compare?,earlier,trees,RingAlkeneDonors.End.first?,RingAlkeneDonors.compareTrees?,score,
            RingDonorRoutes.Outcome.senior?,pos,ne_of_gt pos]

structure RoutePlan where
  frame : RingAlkeneAuxiliary.Frame
  plan : Plan

def route? (m : RawMolecule) (read : Reading) (p q : Nat) (lp rp : List Nat) : Option RoutePlan := do
  guard (RingAlkeneConfiguration.supportedWithIsotopes m && m.bondOrder p q == 2)
  let l ← endpoint? m read p q lp
  let r ← endpoint? m read q p rp
  let f := RingAlkeneAuxiliary.Frame.mk p q l.a l.b r.a r.b
  return ⟨f,⟨← read f,l.comparison,r.comparison⟩⟩

def RoutePlan.outcome (r : RoutePlan) (g : Geometry) :=
  (RingAlkeneAuxiliary.BondPlan.coupled r.frame r.plan.left r.plan.right).outcome? g

/-- An accepted law predicts the difference between both physical-coordinate
route evaluations whenever the two frame readings and donor signs are realized. -/
theorem geometry_disagreement (r s : RoutePlan) (law : Law) (g : Geometry) (h : Model)
    (accepted : discover? ⟨r.plan,s.plan⟩ = some law)
    (hr : r.plan.Realized h g) (hs : s.plan.Realized h g)
    (fr : r.frame.measure g = some r.plan.cis) (fs : s.frame.measure g = some s.plan.cis) :
    (r.outcome g != s.outcome g) = law.value h := by
  simpa only [Comparison.differs,evaluate_geometry _ _ _ _ hr fr,evaluate_geometry _ _ _ _ hs fs,RoutePlan.outcome]
    using discover_sound _ law accepted h


theorem quotient_geometry (r s : RoutePlan) (ps : List Pair) (rows : Rows) (g : Geometry) (h : Model)
    (accepted : quotient? ⟨r.plan,s.plan⟩ ps = some rows)
    (hr : r.plan.Realized h g) (hs : s.plan.Realized h g)
    (fr : r.frame.measure g = some r.plan.cis) (fs : s.frame.measure g = some s.plan.cis) (d : Bool) :
    (signature ps h,d) ∈ rows ↔ (r.outcome g != s.outcome g) = d := by
  simpa only [Comparison.differs,evaluate_geometry _ _ _ _ hr fr,evaluate_geometry _ _ _ _ hs fs,RoutePlan.outcome]
    using quotient_exact _ ps rows accepted h d

end TetraStereo.Engine.RingRootParity
assert_kernel_only TetraStereo.Engine.RingRootParity.query_exact
assert_kernel_only TetraStereo.Engine.RingRootParity.disagreement_exact
assert_kernel_only TetraStereo.Engine.RingRootParity.endpoint_senior
assert_kernel_only TetraStereo.Engine.RingRootParity.geometry_disagreement
assert_kernel_only TetraStereo.Engine.RingRootParity.allowed_exact
assert_kernel_only TetraStereo.Engine.RingRootParity.two_ends_disagree
assert_kernel_only TetraStereo.Engine.RingRootParity.quotient_fails_iff
assert_kernel_only TetraStereo.Engine.RingRootParity.full_suffices
assert_kernel_only TetraStereo.Engine.RingRootParity.quotient_geometry
