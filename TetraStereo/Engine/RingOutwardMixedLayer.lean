import TetraStereo.Engine.RingOutwardOriginDepth

/-! Exact order certificate for an outward comparison sphere with a real
slot. The coordinate of a real slot is the comparison sphere itself. -/
namespace TetraStereo.Engine.RingOutwardMixedLayer
open OneCenter RawMolecule RingAuxiliaryClosureChoice RingOutwardOriginDepth

private def below (ds : List Nat) (s : Nat) := (ds.filter (· < s)).max?
private def above (ds : List Nat) (s : Nat) := (ds.filter (s < ·)).min?

/-- The two shallowest distinct depths suffice for strict duplicate order. Relative to the
real slot, check the neighbouring distinct depths and any coincident depth. -/
def check (ds : List Nat) (s f : Nat) : Bool :=
  (firstMidpoint? ds).all (fun n => decide (2*f < n)) &&
    (below ds s).all (fun d => decide (gap f d < s)) &&
    (!decide (s ∈ ds) || gap f s == s) &&
    (above ds s).all (fun d => decide (s < gap f d))

private theorem below_exact {ds : List Nat} {s f : Nat}
    (ordered : ∀ a ∈ ds, ∀ b ∈ ds, a < b → gap f a < gap f b) :
    (below ds s).all (fun d => decide (gap f d < s)) = true ↔
      ∀ d ∈ ds, d < s → gap f d < s := by
  unfold below
  cases eqn : (ds.filter (· < s)).max? with
  | none =>
    have empty := List.max?_eq_none_iff.mp eqn
    simp only [Option.all_none,eq_self,true_iff]
    intro d hd lt
    have mem : d ∈ ds.filter (· < s) := List.mem_filter.mpr ⟨hd,decide_eq_true lt⟩
    rw [empty] at mem
    contradiction
  | some k =>
    obtain ⟨hk,largest⟩ := List.max?_eq_some_iff.mp eqn
    obtain ⟨ink,kl⟩ := List.mem_filter.mp hk
    simp only [Option.all_some,decide_eq_true_eq]
    constructor
    · intro bound d hd lt
      have le := largest d (List.mem_filter.mpr ⟨hd,decide_eq_true lt⟩)
      rcases le.lt_or_eq with smaller | rfl
      · exact (ordered d hd k ink smaller).trans bound
      · exact bound
    · intro ok
      exact ok k ink (of_decide_eq_true kl)

private theorem above_exact {ds : List Nat} {s f : Nat}
    (ordered : ∀ a ∈ ds, ∀ b ∈ ds, a < b → gap f a < gap f b) :
    (above ds s).all (fun d => decide (s < gap f d)) = true ↔
      ∀ d ∈ ds, s < d → s < gap f d := by
  unfold above
  cases eqn : (ds.filter (s < ·)).min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp eqn
    simp only [Option.all_none,eq_self,true_iff]
    intro d hd lt
    have mem : d ∈ ds.filter (s < ·) := List.mem_filter.mpr ⟨hd,decide_eq_true lt⟩
    rw [empty] at mem
    contradiction
  | some k =>
    obtain ⟨hk,least⟩ := List.min?_eq_some_iff.mp eqn
    obtain ⟨ink,kl⟩ := List.mem_filter.mp hk
    simp only [Option.all_some,decide_eq_true_eq]
    constructor
    · intro bound d hd lt
      have le := least d (List.mem_filter.mpr ⟨hd,decide_eq_true lt⟩)
      rcases le.lt_or_eq with smaller | rfl
      · exact bound.trans (ordered k ink d hd smaller)
      · exact bound
    · intro ok
      exact ok k ink (of_decide_eq_true kl)

/-- A real slot is coded as none. Duplicate slots carry their represented
depth. Both tags are retained if a real and a duplicate start tied. -/
def slots (ds : List Nat) : List (Option Nat) := none :: ds.map some
def score (f s : Nat) : Option Nat → Nat
  | none => s
  | some d => gap f d

theorem exact_layer (ds : List Nat) (s f : Nat) : check ds s f = true ↔
    ∀ a ∈ slots ds, ∀ b ∈ slots ds, (score 0 s a < score 0 s b ↔ score f s a < score f s b) := by
  have zero (x : Nat) : gap 0 x = x := by simp [gap]
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    beq_iff_eq,← all_priorities]
  constructor
  · rintro ⟨⟨⟨ordered,lo⟩,eqn⟩,hi⟩
    have lower := (below_exact ordered).mp lo
    have upper := (above_exact ordered).mp hi
    have mixed (d : Nat) (hd : d ∈ ds) :
        (d < s ↔ gap f d < s) ∧ (s < d ↔ s < gap f d) := by
      rcases lt_trichotomy d s with lt | rfl | gt
      · have := lower d hd lt; omega
      · rcases eqn with off | tie
        · contradiction
        · omega
      · have := upper d hd gt; omega
    intro a ha b hb
    cases a <;> cases b <;> simp_all [slots,score]
    rename_i x y
    rcases lt_trichotomy x y with lt | rfl | gt
    · have := ordered _ ha _ hb lt; omega
    · simp
    · have := ordered _ hb _ ha gt; omega
  · intro ok
    have duplicates (x : Nat) (hx : x ∈ ds) (y : Nat) (hy : y ∈ ds) :
        x < y ↔ gap f x < gap f y := by
      simpa [score,zero] using ok (some x) (by simp [slots,hx]) (some y) (by simp [slots,hy])
    have ordered := fun x hx y hy => (duplicates x hx y hy).mp
    have mixed (x : Nat) (hx : x ∈ ds) :
        (x < s ↔ gap f x < s) ∧ (s < x ↔ s < gap f x) := by
      exact ⟨by simpa [score,zero] using ok (some x) (by simp [slots,hx]) none (by simp [slots]),
        by simpa [score,zero] using ok none (by simp [slots]) (some x) (by simp [slots,hx])⟩
    refine ⟨⟨⟨ordered,(below_exact ordered).mpr fun d hd => (mixed d hd).1.mp⟩,?_⟩,
      (above_exact ordered).mpr fun d hd => (mixed d hd).2.mp⟩
    by_cases hs : s ∈ ds
    · right; have := mixed s hs; omega
    · exact Or.inl hs

abbrev Row := List (List Nat × Option Nat)

/-- Preserve the actual ranked addresses and the real/copy distinction
from an emitted key. Multiple-bond copies use the represented address. -/
def rows? (k : CanonicalBranchKey) : Option (List Row) :=
  k.sourceNodes.mapM fun row => row.mapM fun (p,n) => do
    match n.provenance with
    | .realAtom => return (p,none)
    | .ringDuplicate _ | .multipleBondDuplicate _ =>
      return (p,some (← localDistance? 0 0 n))
    | .phantom _ => none

private def depths (x y : Row) := (x ++ y).filterMap Prod.snd

private def emit (f s : Nat) (row : Row) : List CanonicalNatEntry :=
  row.map fun (p,a) => (p,score f s a)

private theorem entry_mem {r : Row} {e : List Nat × Option Nat} (he : e ∈ r) :
    e.2 ∈ slots (r.filterMap Prod.snd) := by
  obtain ⟨p,a⟩ := e
  cases a with
  | none => simp [slots]
  | some d =>
    have hit : d ∈ r.filterMap Prod.snd := List.mem_filterMap.mpr ⟨(p,some d),he,rfl⟩
    simpa [slots] using hit

private theorem row_exact (f s : Nat) (x y : Row) (ok : check (depths x y) s f = true) :
    compareSparseCanonicalLayer compareRule1bRootDistance (emit 0 s x) (emit 0 s y) =
    compareSparseCanonicalLayer compareRule1bRootDistance (emit f s x) (emit f s y) := by
  have all := (exact_layer _ _ _).mp ok
  have pair (a : List Nat × Option Nat) (ha : a ∈ x) (b : List Nat × Option Nat) (hb : b ∈ y) :
      compareSparseCanonicalEntry compareRule1bRootDistance (a.1,score 0 s a.2) (b.1,score 0 s b.2) =
      compareSparseCanonicalEntry compareRule1bRootDistance (a.1,score f s a.2) (b.1,score f s b.2) := by
    have ma := entry_mem (List.mem_append_left y ha)
    have mb := entry_mem (List.mem_append_right x hb)
    have h := all _ ma _ mb
    have k := all _ mb _ ma
    have cmp : compareRule1bRootDistance (score 0 s a.2) (score 0 s b.2) =
        compareRule1bRootDistance (score f s a.2) (score f s b.2) := by
      simp only [compareRule1bRootDistance,flip,Nat.compare_eq_ite_lt,h,k]
    simp only [compareSparseCanonicalEntry,compareLex,Ordering.byKey]
    rw [cmp]
  unfold compareSparseCanonicalLayer emit
  clear all ok
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      simp only [List.map_cons,List.compareLex_cons_cons]
      rw [pair a List.mem_cons_self b List.mem_cons_self,ih y]
      exact fun l hl r hr => pair l (List.mem_cons_of_mem _ hl) r (List.mem_cons_of_mem _ hr)

/-- Sphere coordinates increase together on the two ranked tables. -/
def table (f : Nat) : Nat → List Row → List (List CanonicalNatEntry)
  | _,[] => []
  | s,r::rs => emit f s r :: table f (s+1) rs

def tableCheck (f : Nat) : Nat → List Row → List Row → Bool
  | s,x::xs,y::ys => check (depths x y) s f && tableCheck f (s+1) xs ys
  | _,_,_ => true

theorem table_exact (f s : Nat) (xs ys : List Row) (ok : tableCheck f s xs ys = true) :
    compareSparseCanonicalLayers compareRule1bRootDistance (table 0 s xs) (table 0 s ys) =
      compareSparseCanonicalLayers compareRule1bRootDistance (table f s xs) (table f s ys) := by
  induction xs generalizing s ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      unfold compareSparseCanonicalLayers
      simp only [table,List.compareLex_cons_cons,row_exact f s x y head]
      exact congrArg _ (ih (s+1) ys tail)

/-- Transport the complete native constitutional comparison on fixed ranked
layouts. This includes the incomplete-key guard and the isotope tie-break. -/
theorem constitutional (f s : Nat) (xs ys : List Row) (ok : tableCheck f s xs ys = true)
    (x y : CanonicalBranchKey) :
    compareCanonicalBranchKeys? {x with rule1b := table 0 s xs} {y with rule1b := table 0 s ys} =
    compareCanonicalBranchKeys? {x with rule1b := table f s xs} {y with rule1b := table f s ys} := by
  simp only [compareCanonicalBranchKeys?,compareCanonicalBranchKeys,compareLex,Ordering.byKey,table_exact f s xs ys ok]

end TetraStereo.Engine.RingOutwardMixedLayer
assert_kernel_only TetraStereo.Engine.RingOutwardMixedLayer.exact_layer
assert_kernel_only TetraStereo.Engine.RingOutwardMixedLayer.constitutional
