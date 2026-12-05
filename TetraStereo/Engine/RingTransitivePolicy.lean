import TetraStereo.Engine.RingMixedPolicyReport

/-! Extend finite mixed real/duplicate observations to a transitive order of
both infinite depth chains. Positions increase as priority decreases. -/
namespace TetraStereo.Engine.RingTransitivePolicy
open RingMixedPrecedence RingMixedPolicySearch RingMixedPolicySearch.Program

private abbrev Observation := Question × Ordering

private def peak (f : α → Nat) : List α → Nat
  | [] => 0
  | a::as => max (f a) (peak f as)

private theorem peak_le {f : α → Nat} {as : List α} {n : Nat} :
    peak f as ≤ n ↔ ∀ a ∈ as, f a ≤ n := by
  induction as with
  | nil => simp [peak]
  | cons a as ih => simp [peak,ih]

private theorem le_peak {f : α → Nat} {as : List α} {a : α} (h : a ∈ as) : f a ≤ peak f as :=
  (peak_le.mp (Nat.le_refl _)) a h

/-- Lookup semantics agree with the search even on externally supplied lists
with shadowed keys. Search-generated transcripts have fresh keys. -/
private def observations (w : World) := w.filter fun (q,o) => w.lookup q == some o

private theorem observed {q o w} : (q,o) ∈ observations w ↔ w.lookup q = some o := by
  simp only [observations,List.mem_filter,beq_iff_eq]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    induction w with
    | nil => simp at h
    | cons e es ih =>
      obtain ⟨a,v⟩ := e
      by_cases same : q = a
      · subst a; simp at h; simp [h]
      · have diff := beq_eq_false_iff_ne.mpr same
        exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup_cons,diff] using h))

private def span (w : World) := peak (fun e : Observation => e.1.1) w + 2
private def realPos (k s : Nat) := (s+1)*k

/-- A lower bound at copy i has to leave room for the next d-i copies. -/
private def floorAt (k d : Nat) (e : Observation) : Nat :=
  if e.1.1 ≤ d ∧ e.2 ≠ .gt then
    realPos k e.1.2 + (if e.2 = .lt then 1 else 0) - e.1.1
  else 0

private def copyPos (w : World) (d : Nat) :=
  d + peak (floorAt (span w) d) w

private theorem copy_strict (w : World) : StrictMono (copyPos w) := by
  intro i j lt
  have mono : peak (floorAt (span w) i) w ≤ peak (floorAt (span w) j) w := by
    apply peak_le.mpr
    intro e mem
    apply Nat.le_trans _ (le_peak mem)
    unfold floorAt
    by_cases h : e.1.1 ≤ i ∧ e.2 ≠ .gt
    · have hj : e.1.1 ≤ j ∧ e.2 ≠ .gt := ⟨Nat.le_trans h.1 lt.le,h.2⟩
      simp only [if_pos h,if_pos hj,Nat.le_refl]
    · rw [if_neg h]; exact Nat.zero_le _
  unfold copyPos
  omega

private theorem real_strict (w : World) : StrictMono (realPos (span w)) := by
  intro i j lt
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by unfold span; omega)

private def assignment (w : World) : Policy :=
  fun d s => compare (realPos (span w) s) (copyPos w d)

private theorem cmp_mono {f : Nat → Nat} (h : StrictMono f) (a b : Nat) :
    compare (f a) (f b) = compare a b := by
  rcases lt_trichotomy a b with lt | rfl | gt
  · simp [Nat.compare_eq_lt.mpr lt,Nat.compare_eq_lt.mpr (h lt)]
  · simp
  · simp [Nat.compare_eq_gt.mpr gt,Nat.compare_eq_gt.mpr (h gt)]

private theorem positions_trans {copy real : Nat → Nat} (hc : StrictMono copy) (hr : StrictMono real) :
    Std.TransCmp (slot (fun d s => compare (real s) (copy d))) := by
  let pos := fun (a : Slot) => if a.1 then copy a.2 else real a.2
  have key (a b : Slot) : slot (fun d s => compare (real s) (copy d)) a b = compare (pos b) (pos a) := by
    obtain ⟨i,x⟩ := a
    obtain ⟨j,y⟩ := b
    cases i <;> cases j <;>
      simp [pos,slot,OneCenter.RawMolecule.compareRule1bRootDistance,flip,cmp_mono hc,cmp_mono hr]
    exact (Std.OrientedCmp.eq_swap ..).symm
  exact {
    eq_swap := fun {a b} => by rw [key,key]; exact Std.OrientedCmp.eq_swap ..
    isLE_trans := fun h j => by rw [key] at h j ⊢; exact Std.TransCmp.isLE_trans j h }

private theorem assignment_trans (w : World) : Std.TransCmp (slot (assignment w)) :=
  positions_trans (copy_strict w) (real_strict w)

/-- In any transitive merge, a lower bound from real depth s at copy i
precedes an upper bound from real depth t at copy j ≥ i. Coincidence
requires a single shared tie. -/
private theorem boundary (p : Policy) [Std.TransCmp (slot p)] {i j s t : Nat}
    (ij : i ≤ j) (lo : p i s ≠ .gt) (hi : p j t ≠ .lt) :
    s < t ∨ (s = t ∧ i = j ∧ p i s = .eq ∧ p j t = .eq) := by
  have a : (slot p (false,s) (true,i)).isGE := by
    cases h : p i s <;> simp_all [slot]
  have b : (slot p (true,i) (true,j)).isGE := by
    change (compare j i).isGE
    rcases ij.lt_or_eq with lt | rfl
    · simp [Nat.compare_eq_gt.mpr lt]
    · simp
  have c : (slot p (true,j) (false,t)).isGE := by
    cases h : p j t <;> simp_all [slot]
  have ac := Std.TransCmp.isGE_trans (Std.TransCmp.isGE_trans a b) c
  change (compare t s).isGE at ac
  rcases lt_trichotomy s t with st | rfl | ts
  · exact Or.inl st
  · have ji : i = j := by
      by_contra ne
      have strict : slot p (true,i) (true,j) = .gt := Nat.compare_eq_gt.mpr (by omega)
      have absurd := Std.TransCmp.gt_of_gt_of_isGE (Std.TransCmp.gt_of_isGE_of_gt a strict) c
      change compare s s = .gt at absurd
      simp at absurd
    subst j
    cases h : p i s <;> simp_all
  · simp [Nat.compare_eq_lt.mpr ts] at ac

/-- At a fixed real depth, all shallower copies win whenever a deeper
copy wins. A mixed equality counts as a non-win here. -/
theorem shallower_wins (p : Policy) [Std.TransCmp (slot p)] {i j s}
    (ij : i ≤ j) (win : p j s = .gt) : p i s = .gt := by
  by_contra lose
  have h := boundary p ij lose (show p j s ≠ .lt by simp [win])
  simp_all

/-- On the first n duplicate depths, the possible Boolean patterns of strict
wins are precisely the n+1 initial segments. Every cutoff is realized by
one global transitive comparator on the two infinite chains. -/
theorem winning_patterns (n s : Nat) (wins : Nat → Prop) :
    (∃ p, Std.TransCmp (slot p) ∧ ∀ d < n, (p d s = .gt ↔ wins d)) ↔
    ∃ cut ≤ n, ∀ d < n, (d < cut ↔ wins d) := by
  constructor
  · rintro ⟨p,inst,obs⟩
    induction n with
    | zero => exact ⟨0,Nat.le_refl _,by omega⟩
    | succ n ih =>
      by_cases last : p n s = .gt
      · refine ⟨n+1,Nat.le_refl _,?_⟩
        intro d hd
        exact ⟨fun _ => (obs d hd).mp (shallower_wins p (by omega) last),fun _ => hd⟩
      · obtain ⟨cut,le,h⟩ := ih (fun d hd => obs d (by omega))
        refine ⟨cut,by omega,?_⟩
        intro d hd
        by_cases inside : d < n
        · exact h d inside
        · have eqn : d = n := by omega
          subst d
          have neg := (obs n (by omega)).not.mp last
          simp [Nat.not_lt.mpr le,neg]
  · rintro ⟨cut,_,h⟩
    let p : Policy := fun d t => compare (t+cut) (d+s)
    have lawful : Std.TransCmp (slot p) := positions_trans
      (copy := fun d => d+s) (real := fun t => t+cut) (fun _ _ h => by dsimp; omega)
      (fun _ _ h => by dsimp; omega)
    refine ⟨p,lawful,?_⟩
    intro d hd
    rw [← h d hd]
    simp [p,Nat.compare_eq_gt,Nat.add_comm s cut]

private theorem enough_room (w : World) {s t d} (depth : d ∈ w.map (fun e => e.1.1)) (st : s < t) :
    realPos (span w) s + 1 + d < realPos (span w) t := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp depth
  have hd := le_peak (f := fun e : Observation => e.1.1) he
  have step : realPos (span w) (s+1) ≤ realPos (span w) t :=
    (real_strict w).monotone st
  simp only [realPos,Nat.add_mul,Nat.one_mul] at step ⊢
  change e.1.1 ≤ _ at hd
  unfold span at *
  omega

/-- When the earlier copy is weakly below one real and the later copy
weakly above another, the real depths must advance strictly, except at
the same equality. This includes coincident copy or real depths. -/
def Compatible (e f : Question × Ordering) : Prop :=
  e.1.1 ≤ f.1.1 → e.2 ≠ .gt → f.2 ≠ .lt →
    e.1.2 < f.1.2 ∨ (e.1.2 = f.1.2 ∧ e.1.1 = f.1.1 ∧ e.2 = .eq ∧ f.2 = .eq)

instance (e f : Question × Ordering) : Decidable (Compatible e f) := by
  unfold Compatible
  infer_instance

private theorem assigned_fits (w : World)
    (clear : ∀ e ∈ w, ∀ f ∈ w, Compatible e f) (d s : Nat) (o : Ordering)
    (mem : ((d,s),o) ∈ w) : assignment w d s = o := by
  have depth : d ∈ w.map (fun e => e.1.1) := List.mem_map.mpr ⟨_,mem,rfl⟩
  have base : d < realPos (span w) s := by
    have hd := le_peak (f := fun e : Observation => e.1.1) mem
    have step : realPos (span w) 0 ≤ realPos (span w) s := (real_strict w).monotone (Nat.zero_le _)
    simp only [realPos,Nat.zero_add,Nat.one_mul] at step
    unfold span at step
    change d ≤ _ at hd
    unfold realPos span
    omega
  have lower (live : o ≠ .gt) :
      realPos (span w) s + (if o = .lt then 1 else 0) ≤ copyPos w d := by
    have h := le_peak (f := floorAt (span w) d) mem
    simp [floorAt,live] at h
    unfold copyPos
    omega
  have upper (live : o ≠ .lt) :
      copyPos w d ≤ realPos (span w) s - (if o = .gt then 1 else 0) := by
    let cap := realPos (span w) s - (if o = .gt then 1 else 0)
    have room : d ≤ cap := by dsimp [cap]; split <;> omega
    have bound : peak (floorAt (span w) d) w ≤ cap - d := by
      apply peak_le.mpr
      rintro ⟨⟨i,t⟩,v⟩ hi
      simp only [floorAt]
      split
      · rename_i h
        rcases clear _ hi _ mem h.1 h.2 live with lt | ⟨rfl,rfl,rfl,rfl⟩
        · have gap := enough_room w depth (show t < s from lt)
          dsimp [cap]
          split <;> split <;> omega
        · simp_all [cap]
      · omega
    unfold copyPos
    change _ ≤ cap
    omega
  unfold assignment
  cases o with
  | lt => exact Nat.compare_eq_lt.mpr (by have h := lower (by decide); simp at h; omega)
  | eq => exact Nat.compare_eq_eq.mpr (by have h := lower (by decide); have u := upper (by decide); simp at h u; omega)
  | gt => exact Nat.compare_eq_gt.mpr (by have u := upper (by decide); simp at u; omega)

/-- A constructive extension. Failure means no transitive mixed policy fits. -/
def extend? (w : World) : Option Policy :=
  let es := observations w
  let p := assignment es
  if es.all (fun e => p e.1.1 e.1.2 == e.2) then some p else none

theorem extend_sound {w p} (ok : extend? w = some p) : Std.TransCmp (slot p) ∧ fits w p := by
  simp only [extend?] at ok
  split at ok
  · cases ok
    refine ⟨assignment_trans _,?_⟩
    intro q o found
    rename_i h
    exact beq_iff_eq.mp (List.all_eq_true.mp h _ (observed.mpr found))
  · contradiction

/-- Two observations always suffice to explain failure of extension. -/
theorem crossing_criterion (w : World) :
    (∀ e ∈ observations w, ∀ f ∈ observations w, Compatible e f) ↔
    ∃ p, Std.TransCmp (slot p) ∧ fits w p := by
  constructor
  · intro clear
    refine ⟨assignment (observations w),assignment_trans _,?_⟩
    intro q o found
    exact assigned_fits _ clear _ _ _ (observed.mpr found)
  · rintro ⟨p,inst,ok⟩ e he f hf
    have a := ok _ _ (observed.mp he)
    have b := ok _ _ (observed.mp hf)
    unfold Compatible
    rw [← a,← b]
    exact boundary p

/-- Return the two incompatible recorded observations when extension fails. -/
def conflict? (w : World) : Option ((Question × Ordering) × (Question × Ordering)) :=
  let es := observations w
  es.findSome? fun e => (es.find? fun f => decide (¬ Compatible e f)).map (e,·)

theorem no_conflict_iff (w : World) :
    conflict? w = none ↔ ∃ p, Std.TransCmp (slot p) ∧ fits w p := by
  rw [← crossing_criterion]
  simp [conflict?]

theorem conflict_sound {w e f} (h : conflict? w = some (e,f)) :
    w.lookup e.1 = some e.2 ∧ w.lookup f.1 = some f.2 ∧ ¬ Compatible e f := by
  obtain ⟨a,ha,hit⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨b,found,eqn⟩ := Option.map_eq_some_iff.mp hit
  cases eqn
  have bad := List.find?_some found
  exact ⟨observed.mp ha,observed.mp (List.mem_of_find?_eq_some found),of_decide_eq_true bad⟩

theorem extend_complete {w p} [Std.TransCmp (slot p)] (ok : fits w p) :
    ∃ q, extend? w = some q := by
  have clear := (crossing_criterion w).mpr ⟨p,inferInstance,ok⟩
  have allOk : (observations w).all (fun e => assignment (observations w) e.1.1 e.1.2 == e.2) := by
    apply List.all_eq_true.mpr
    rintro ⟨⟨d,s⟩,o⟩ mem
    exact beq_iff_eq.mpr (assigned_fits _ clear d s o mem)
  exact ⟨assignment (observations w),by simp [extend?,allOk]⟩

/-- Outcomes realizable by transitive global policies, including ties. -/
def outcomes [DecidableEq α] (t : Program α) := ((t.leaves []).filterMap fun (x,w) =>
  if (conflict? w).isNone then some x else none).dedup

theorem outcomes_exact [DecidableEq α] (t : Program α) (x : α) :
    x ∈ outcomes t ↔ ∃ p, Std.TransCmp (slot p) ∧ t.run p = x := by
  simp only [outcomes,List.mem_dedup,List.mem_filterMap]
  constructor
  · rintro ⟨⟨a,w⟩,mem,h⟩
    cases ok : conflict? w with
    | some _ => simp [ok] at h
    | none =>
      simp [ok] at h
      subst x
      obtain ⟨p,trans,fit⟩ := (no_conflict_iff w).mp ok
      exact ⟨p,trans,(leaf_sound t [] mem _ fit).2⟩
  · rintro ⟨p,inst,rfl⟩
    obtain ⟨w,mem,fit⟩ := leaf_complete t [] p (by simp [fits])
    have ok := (no_conflict_iff w).mpr ⟨p,inst,fit⟩
    exact ⟨_,mem,by simp [ok]⟩

end TetraStereo.Engine.RingTransitivePolicy
assert_kernel_only TetraStereo.Engine.RingTransitivePolicy.winning_patterns
assert_kernel_only TetraStereo.Engine.RingTransitivePolicy.conflict_sound
assert_kernel_only TetraStereo.Engine.RingTransitivePolicy.extend_sound
assert_kernel_only TetraStereo.Engine.RingTransitivePolicy.extend_complete
assert_kernel_only TetraStereo.Engine.RingTransitivePolicy.outcomes_exact
