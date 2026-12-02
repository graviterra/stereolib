import TetraStereo.Engine.RingCoreCopies

/-! Locate a change in a final reading caused by counting one more core bond once.
A switch on another background can matter even when every switch from the original
background alone leaves the reading fixed. -/
namespace TetraStereo.Engine.RingCorePolicyChange
open RingCoreCopies (Edges)

/-- Return one permitted subset satisfying the test. The search retains one branch
at a time and stops at the first witness. -/
private def findChoice : Edges → (Edges → Bool) → Option Edges
  | [], test => if test [] then some [] else none
  | e :: es, test =>
    (findChoice es test).orElse fun _ =>
      (findChoice es (fun s => test (e :: s))).map (e :: ·)

private theorem findChoice_some (es : Edges) (test : Edges → Bool) (s : Edges)
    (h : findChoice es test = some s) : s.Sublist es ∧ test s = true := by
  induction es generalizing test s with
  | nil =>
    simp only [findChoice] at h
    split at h <;> simp_all
  | cons e es ih =>
    simp only [findChoice] at h
    cases old : findChoice es test with
    | some xs =>
      have eq : xs = s := by simpa [old] using h
      subst s
      obtain ⟨sub,ok⟩ := ih _ _ old
      exact ⟨sub.cons _,ok⟩
    | none =>
      have h' : (findChoice es (fun ys => test (e :: ys))).map (e :: ·) = some s := by
        simpa [old] using h
      obtain ⟨ys,found,rfl⟩ := Option.map_eq_some_iff.mp h'
      obtain ⟨sub,ok⟩ := ih _ _ found
      exact ⟨sub.cons₂ _,ok⟩

private theorem findChoice_none (es : Edges) (test : Edges → Bool) :
    findChoice es test = none ↔ ∀ s, s.Sublist es → test s = false := by
  induction es generalizing test with
  | nil => simp [findChoice]
  | cons e es ih =>
    constructor
    · intro h s sub
      cases a : findChoice es test with
      | some xs => simp [findChoice,a] at h
      | none =>
        have b : findChoice es (fun ys => test (e :: ys)) = none := by
          simpa [findChoice,a] using h
        rcases List.sublist_cons_iff.mp sub with h' | ⟨ys,rfl,h'⟩
        · exact (ih _).mp a _ h'
        · exact (ih _).mp b _ h'
    · intro h
      have a := (ih test).mpr (fun s hs => h s (hs.cons _))
      have b := (ih (fun ys => test (e :: ys))).mpr (fun s hs => h _ (hs.cons₂ _))
      simp [findChoice,a,b]

/-- Bisect prefix lengths. Only the two bracketing readings matter. No monotonicity
of the intermediate priorities or assignments is required. -/
private def boundary (agrees : Nat → Bool) (lo hi : Nat)
    (lt : lo < hi) (left : agrees lo = true) (right : agrees hi = false) :
    {k : Nat // lo ≤ k ∧ k < hi ∧ agrees k = true ∧ agrees (k+1) = false} :=
  if gap : lo + 1 < hi then
    let mid := (lo + hi) / 2
    have lm : lo < mid := by dsimp [mid]; omega
    have mh : mid < hi := by dsimp [mid]; omega
    match h : agrees mid with
    | true =>
      let k := boundary agrees mid hi mh h right
      ⟨k.val,by have := k.property; exact ⟨by omega,this.2⟩⟩
    | false =>
      let k := boundary agrees lo mid lm left h
      ⟨k.val,by have := k.property; exact ⟨this.1,by omega,this.2.2⟩⟩
  else ⟨lo,by
    have eq : lo + 1 = hi := by omega
    exact ⟨le_rfl,lt,left,eq.symm ▸ right⟩⟩
termination_by hi - lo
decreasing_by all_goals omega

structure Change (α : Type) where
  /-- Interior bonds already counted once, in axis traversal order. -/
  background : Edges
  /-- One additional interior bond to count once. -/
  bond : Nat × Nat
  /-- The reading after adding this bond. Absence is distinguishable from another letter. -/
  afterReading : Option α
  deriving Repr, DecidableEq

def Change.Valid {α : Type} (c : Change α) (edges : Edges) (read : Edges → Option α) (x : α) : Prop :=
  (c.background ++ [c.bond]).Sublist edges ∧ read c.background = some x ∧
    read (c.background ++ [c.bond]) = c.afterReading ∧ c.afterReading ≠ some x

inductive Audit (α : Type) where
  | invariant (reading : α)
  | sensitive (reading : α) (change : Change α)
  deriving Repr, DecidableEq

/-- Reuse the successful unmodified reading. A differing choice supplies a path
of prefixes to bisect; the final adjacent prefixes are two actual policy runs. -/
private def localize {α : Type} [DecidableEq α] (read : Edges → Option α) (x : α)
    (base : read [] = some x) (s : Edges) (different : read s ≠ some x) :
    {c : Change α // c.Valid s read x} := by
  let agrees := fun n => decide (read (s.take n) = some x)
  have first : agrees 0 = true := by simp [agrees,base]
  have last : agrees s.length = false := by simp [agrees,different]
  have pos : 0 < s.length := by cases s <;> simp_all
  let k := boundary agrees 0 s.length pos first last
  have bound := k.property.2.1
  have yes := k.property.2.2.1
  have no := k.property.2.2.2
  let e := s[k.val]
  have step : s.take (k.val + 1) = s.take k.val ++ [e] := List.take_succ_eq_append_getElem bound
  let after := read (s.take k.val ++ [e])
  refine ⟨⟨s.take k.val,e,after⟩,?_,?_,rfl,?_⟩
  · rw [← step]
    exact List.take_sublist ..
  · simpa [agrees] using yes
  · simpa [after,agrees,step] using no

def Correct {α : Type} [DecidableEq α] (edges : Edges) (read : Edges → Option α) :
    Option (Audit α) → Prop
  | none => read [] = none
  | some (.invariant x) => RingCoreCopies.consensus? edges read = some x ∧ read [] = some x
  | some (.sensitive x c) => read [] = some x ∧ c.Valid edges read x ∧ RingCoreCopies.consensus? edges read = none

private def certifiedAudit {α : Type} [DecidableEq α] (edges : Edges) (read : Edges → Option α) :
    {r : Option (Audit α) // Correct edges read r} :=
  match base : read [] with
  | none => ⟨none,base⟩
  | some x =>
    match found : findChoice edges (fun s => decide (read s ≠ some x)) with
    | none => ⟨some (.invariant x), (RingCoreCopies.consensus_iff ..).mpr (fun s hs => by
        simpa using (findChoice_none ..).mp found s hs),base⟩
    | some s => by
      have witness := findChoice_some _ _ _ found
      have sub := witness.1
      have bad := witness.2
      let current := localize read x base s (of_decide_eq_true bad)
      have v := current.property
      refine ⟨some (.sensitive x current.val),base,⟨v.1.trans sub,v.2⟩,?_⟩
      cases h : RingCoreCopies.consensus? edges read with
      | none => rfl
      | some y =>
        have allRead := (RingCoreCopies.consensus_iff ..).mp h
        have eq := allRead [] (List.nil_sublist edges)
        have eq' : x = y := Option.some.inj (base.symm.trans eq)
        subst y
        exact False.elim ((of_decide_eq_true bad) (allRead s sub))

def audit? {α : Type} [DecidableEq α] (edges : Edges) (read : Edges → Option α) :=
  (certifiedAudit edges read).val

theorem audit_spec {α : Type} [DecidableEq α] (edges : Edges) (read : Edges → Option α) :
    Correct edges read (audit? edges read) := (certifiedAudit edges read).property

end TetraStereo.Engine.RingCorePolicyChange
assert_kernel_only TetraStereo.Engine.RingCorePolicyChange.audit_spec
