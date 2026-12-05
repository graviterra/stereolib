import TetraStereo.Engine.RingMixedPrimary

/-! Finite decision programs for mixed real/duplicate precedence. Global
policy choices are shared across the whole execution, including rescans. -/
namespace TetraStereo.Engine.RingMixedPolicySearch
open OneCenter RawMolecule RingMixedPrecedence

abbrev Question := Nat × Nat
abbrev World := List (Question × Ordering)

/-- A continuation is evaluated only after the corresponding distance pair
has an answer. All three continuations are structurally smaller programs. -/
inductive Program (α : Type) where
  | done (value : α)
  | ask (question : Question) (next : Ordering → Program α)

namespace Program
def bind : Program α → (α → Program β) → Program β
  | .done a,k => k a
  | .ask q next,k => .ask q fun o => (next o).bind k

def run (p : Policy) : Program α → α
  | .done a => a
  | .ask q next => (next (p q.1 q.2)).run p

@[simp] theorem run_bind (p : Policy) (t : Program α) (k : α → Program β) :
    (t.bind k).run p = (k (t.run p)).run p := by
  induction t with
  | done => rfl
  | ask q next ih => exact ih _

abbrev Attempt (α : Type) := Program (Option α)
def feed (t : Attempt α) (k : α → Attempt β) : Attempt β :=
  t.bind fun x => match x with | none => .done none | some a => k a

@[simp] theorem run_feed (p : Policy) (t : Attempt α) (k : α → Attempt β) :
    (feed t k).run p = (t.run p).bind (fun a => (k a).run p) := by
  simp only [feed,run_bind]
  cases t.run p <;> rfl

def fits (w : World) (p : Policy) := ∀ q o, w.lookup q = some o → p q.1 q.2 = o
def fill (w : World) : Policy := fun d s => (w.lookup (d,s)).getD .eq

private theorem fill_fits (w : World) : fits w (fill w) := by
  rintro ⟨d,s⟩ o h
  simp [fill,h]

private theorem add_fits {w : World} {q : Question} (unset : w.lookup q = none)
    (p : Policy) (o : Ordering) :
    fits ((q,o)::w) p ↔ fits w p ∧ p q.1 q.2 = o := by
  constructor
  · intro ok
    refine ⟨?_,ok q o (by simp)⟩
    intro a v ha
    have ne : q ≠ a := by rintro rfl; simp_all
    exact ok a v (by simpa [List.lookup_cons,show (a == q) = false from beq_eq_false_iff_ne.mpr (Ne.symm ne)] using ha)
  · rintro ⟨old,atQ⟩ a v h
    by_cases eqn : q = a
    · subst a; simp at h; exact atQ.trans h
    · exact old a v (by simpa [List.lookup_cons,show (a == q) = false from beq_eq_false_iff_ne.mpr (Ne.symm eqn)] using h)

/-- Return an actual consistent transcript together with each terminal outcome.
A previously answered question follows its stored edge and never branches again. -/
def leaves : Program α → World → List (α × World)
  | .done a,w => [(a,w)]
  | .ask q next,w =>
    match w.lookup q with
    | some o => (next o).leaves w
    | none => [Ordering.lt,.eq,.gt].flatMap fun o => (next o).leaves ((q,o)::w)

theorem leaf_sound (t : Program α) (w : World) {a v} (hit : (a,v) ∈ t.leaves w) :
    ∀ p, fits v p → fits w p ∧ t.run p = a := by
  induction t generalizing w with
  | done b =>
    simp [leaves] at hit
    rcases hit with ⟨rfl,rfl⟩
    exact fun _ h => ⟨h,rfl⟩
  | ask q next ih =>
    cases h : w.lookup q with
    | some o =>
      rw [leaves,h] at hit
      intro p hp
      obtain ⟨old,obs⟩ := ih o w hit p hp
      exact ⟨old,by simpa [run,old q o h] using obs⟩
    | none =>
      rw [leaves,h] at hit
      obtain ⟨o,_,sub⟩ := List.mem_flatMap.mp hit
      intro p hp
      obtain ⟨filled,obs⟩ := ih o _ sub p hp
      obtain ⟨old,atQ⟩ := (add_fits h p o).mp filled
      exact ⟨old,by simpa [run,atQ] using obs⟩

theorem leaf_complete (t : Program α) (w : World) (p : Policy) (ok : fits w p) :
    ∃ v, (t.run p,v) ∈ t.leaves w ∧ fits v p := by
  induction t generalizing w with
  | done a => exact ⟨w,List.mem_cons_self,ok⟩
  | ask q next ih =>
    let o := p q.1 q.2
    cases h : w.lookup q with
    | some b =>
      simpa only [leaves,h,run,ok q b h] using ih b w ok
    | none =>
      obtain ⟨v,mem,valid⟩ := ih o _ ((add_fits h p o).mpr ⟨ok,rfl⟩)
      refine ⟨v,?_,valid⟩
      rw [leaves,h]
      exact List.mem_flatMap.mpr ⟨o,by cases o <;> simp,mem⟩

def outcomes [DecidableEq α] (t : Program α) : List α := ((t.leaves []).map Prod.fst).dedup

theorem outcomes_exact [DecidableEq α] (t : Program α) (x : α) :
    x ∈ t.outcomes ↔ ∃ p, t.run p = x := by
  simp only [outcomes,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨⟨a,w⟩,mem,rfl⟩
    exact ⟨fill w,(leaf_sound t [] mem _ (fill_fits w)).2⟩
  · rintro ⟨p,rfl⟩
    obtain ⟨v,mem,_⟩ := leaf_complete t [] p (by simp [fits])
    exact ⟨_,mem,rfl⟩
end Program

private def cmpSlot (a b : Slot) : Program Ordering :=
  if a.1 = b.1 then .done (compareRule1bRootDistance a.2 b.2)
  else if a.1 then .ask (a.2,b.2) fun o => .done o
  else .ask (b.2,a.2) fun o => .done o.swap

private theorem run_slot (p : Policy) (a b : Slot) : (cmpSlot a b).run p = slot p a b := by
  rcases a with ⟨i,x⟩; rcases b with ⟨j,y⟩
  cases i <;> cases j <;> rfl

private def lex (cmp : α → α → Program Ordering) : List α → List α → Program Ordering
  | [],[] => .done .eq
  | [],_::_ => .done .lt
  | _::_,[] => .done .gt
  | a::as,b::bs => (cmp a b).bind fun o => if o = .eq then lex cmp as bs else .done o

private theorem run_lex (p : Policy) (cmp : α → α → Program Ordering) (as bs : List α) :
    (lex cmp as bs).run p = as.compareLex (fun a b => (cmp a b).run p) bs := by
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      cases h : (cmp a b).run p <;> simp [lex,Program.run_bind,h,List.compareLex_cons_cons,ih,Program.run]

private def entry (a b : List Nat × Slot) :=
  let path := compareCanonicalPath b.1 a.1
  if path = .eq then cmpSlot a.2 b.2 else Program.done path

private theorem run_table (p : Policy) (x y : Layers) :
    (lex (lex entry) x y).run p = compareSparseCanonicalLayers (slot p) x y := by
  have e (a b : List Nat × Slot) : (entry a b).run p = compareSparseCanonicalEntry (slot p) a b := by
    cases h : compareCanonicalPath b.1 a.1 <;>
      simp [entry,compareSparseCanonicalEntry,compareLex,Ordering.byKey,flip,h,run_slot,Program.run]
  simp only [run_lex,e,compareSparseCanonicalLayers,compareSparseCanonicalLayer]

/-- Ask a mixed question only if the lexicographic comparison reaches it. -/
def compareKeys (a b : CanonicalBranchKey) : Program.Attempt Ordering := Id.run do
  let z := compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a
  if z != .eq then return .done (some z)
  unless a.complete && b.complete do return .done none
  let some x := attach? a | return .done none
  let some y := attach? b | return .done none
  return (lex (lex entry) x y).bind fun o => .done (some (o.then (compareSparseCanonicalLayers compare a.rule2 b.rule2)))

theorem run_keys (p : Policy) (a b : CanonicalBranchKey) :
    (compareKeys a b).run p = RingMixedLigandOrder.byPolicy? p a b := by
  cases hz : compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a <;>
    cases ha : a.complete <;> cases hb : b.complete <;>
    simp [compareKeys,RingMixedLigandOrder.byPolicy?,hz,ha,hb,Program.run]
  cases hx : attach? a <;> cases hy : attach? b <;>
    simp [Program.run,run_table,ordering,hz]

end TetraStereo.Engine.RingMixedPolicySearch
assert_kernel_only TetraStereo.Engine.RingMixedPolicySearch.Program.outcomes_exact
assert_kernel_only TetraStereo.Engine.RingMixedPolicySearch.Program.leaf_sound
assert_kernel_only TetraStereo.Engine.RingMixedPolicySearch.run_keys
