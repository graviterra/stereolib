import TetraStereo.Engine.RingAlkeneValencePolicy

/-! Recover the real/duplicate flags of complete constitutional keys from
their rational atomic labels and occupied child addresses. -/
namespace TetraStereo.Engine.RingRationalLeaves
open OneCenter RawMolecule RingAlkeneRefinement RingAlkeneUniformOrder RingMixedPrecedence
open RingAlkeneValencePolicy RingRationalLigand
open private project from TetraStereo.Engine.RingRationalLigand
open private duplicateSlots from TetraStereo.Engine.RingAuxiliaryClosureChoice
open private same_policy attached_tags from TetraStereo.Engine.RingMixedPrecedence

abbrev Word := List ℚ
abbrev Decoder := Word → Bool

/-- Inspect the leaf first, then up to the requested number of ancestors.
A missing ancestor shortens the word. The current ranked tree supplies
these values, so equal atomic tables always yield the same observations. -/
def word (depth : Nat) (entries : List (List Nat × ℚ)) (addr : List Nat) (z : ℚ) : Word :=
  z :: ((List.range (min depth addr.length)).filterMap fun i => entries.lookup (addr.take (addr.length-1-i)))

private abbrev Slot := List Nat × Word × Bool

private def slots (depth : Nat) (t : Table) : List (List Slot) :=
  let entries := t.flatten
  let occupied := entries.map Prod.fst
  t.map fun row => row.map fun (addr,value) =>
    (addr,word depth entries addr value,!occupied.contains (addr ++ [0]))

private def flag (copy : Decoder) (s : Slot) := (s.1,copy s.2.1 && s.2.2)

/-- Slot zero is occupied exactly when a ranked node has any child. -/
def flags (depth : Nat) (copy : Decoder) (t : Table) := (slots depth t).map (List.map (flag copy))

def Fits (depth : Nat) (copy : Decoder) (k : CanonicalBranchKey) : Prop :=
  duplicateSlots k = flags depth copy (project k)

instance (depth : Nat) (copy : Decoder) (k : CanonicalBranchKey) : Decidable (Fits depth copy k) := by
  unfold Fits
  infer_instance

theorem tied_slots {depth copy a b} (left : Fits depth copy a) (right : Fits depth copy b)
    (tie : compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a = .eq) :
    duplicateSlots a = duplicateSlots b := by
  rw [left,right]
  have same := (compareSparseCanonicalLayers_rat_eq_iff (project a) (project b)).mp
    ((compare_projection a.rule1a b.rule1a).trans tie)
  rw [same]

private theorem orders {depth copy a b} (ha : Fits depth copy a) (hb : Fits depth copy b) (p : Policy) :
    order (completion p compareCanonicalBranchKeys) a b = order compareCanonicalBranchKeys a b := by
  conv_rhs => rw [← native_completion]
  suffices RingMixedLigandOrder.byPolicy? p a b = RingMixedLigandOrder.byPolicy? numeric a b by
    simp [order,completion,this]
  unfold RingMixedLigandOrder.byPolicy?
  dsimp only
  split
  · rfl
  · rename_i tied
    have tags := tied_slots ha hb (by simpa using tied)
    cases ok : a.complete && b.complete with
    | false => simp [guard]
    | true =>
      cases hx : attach? a with
      | none => simp [guard]
      | some x =>
        cases hy : attach? b with
        | none => simp [guard]
        | some y =>
          have same := (attached_tags hx).trans (tags.trans (attached_tags hy).symm)
          simp [guard,ordering,same_policy p numeric x y same]

/-- Each terminal slot contributes its observable word and its actual copy flag.
The final reconstruction checks the alignment of all sparse rows and addresses. -/
def observations (depth : Nat) (k : CanonicalBranchKey) : List (Word × Bool) :=
  (((slots depth (project k)).flatten).zip (duplicateSlots k).flatten).filterMap fun (s,e) =>
    if s.2.2 then some (s.2.1,e.2) else none

def infer (depth : Nat) (keys : List CanonicalBranchKey) : Decoder :=
  let records := keys.flatMap (observations depth)
  fun w => records.contains (w,true)

private theorem zip_marks (f : α → β) (xs : List α) :
    xs.zip (xs.map f) = xs.map (fun a => (a,f a)) := by
  induction xs <;> simp_all

private theorem observed {depth d k} (fits : Fits depth d k) (w : Word) (b : Bool) :
    (w,b) ∈ observations depth k ↔ ∃ s ∈ (slots depth (project k)).flatten,
      s.2.2 = true ∧ s.2.1 = w ∧ d w = b := by
  unfold observations
  rw [fits]
  unfold flags
  rw [← List.map_flatten,zip_marks]
  simp only [List.mem_filterMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨s,mem,rfl⟩,eq⟩
    cases leaf : s.2.2 <;> simp [leaf,flag] at eq
    exact ⟨s,mem,leaf,eq.1,eq.1 ▸ eq.2⟩
  · rintro ⟨s,mem,leaf,rfl,rfl⟩
    exact ⟨_,⟨s,mem,rfl⟩,by simp [flag,leaf]⟩

/-- The learned classifier exists exactly when any classifier of these words
can reconstruct every slot in the collection. -/
theorem inference_complete (depth : Nat) (ks : List CanonicalBranchKey) :
    (∀ k ∈ ks, Fits depth (infer depth ks) k) ↔ ∃ d, ∀ k ∈ ks, Fits depth d k := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨d,hd⟩ k hk
    unfold Fits
    rw [hd k hk]
    apply List.map_congr_left
    intro row hr
    apply List.map_congr_left
    intro s hs
    cases leaf : s.2.2 with
    | false => simp [flag,leaf]
    | true =>
      suffices known : infer depth ks s.2.1 = d s.2.1 by simp [flag,known]
      apply Bool.eq_iff_iff.mpr
      simp only [infer,List.contains_iff_mem,List.mem_flatMap]
      constructor
      · rintro ⟨a,ha,yes⟩
        obtain ⟨_,_,_,_,truth⟩ := (observed (hd a ha) _ _).mp yes
        exact truth
      · intro truth
        exact ⟨k,hk,(observed (hd k hk) _ _).mpr ⟨s,List.mem_flatten.mpr ⟨row,hr,hs⟩,leaf,rfl,truth⟩⟩

def reconstructs (depth : Nat) (ks : List CanonicalBranchKey) : Bool :=
  ks.all fun k => decide (Fits depth (infer depth ks) k)

theorem reconstructs_iff (depth ks) : reconstructs depth ks = true ↔
    ∃ d, ∀ k ∈ ks, Fits depth d k := by
  simpa [reconstructs] using inference_complete depth ks

/-- A strict atomic difference needs no flag decoder. On a tie, learn one
classifier for the actual pair, including when comparing recursive siblings. -/
def compare? (depth : Nat) (a b : CanonicalBranchKey) : Option Ordering :=
  let atomic := compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a
  if atomic != .eq then some atomic else if reconstructs depth [a,b] then
    some (order compareCanonicalBranchKeys a b) else none

theorem comparison_sound (depth) (p : Policy) : Extends (compare? depth) (completion p compareCanonicalBranchKeys) := by
  intro a b o hit
  unfold compare? at hit
  dsimp only at hit
  split at hit
  · rename_i strict
    cases o <;> cases eq : compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a <;>
      simp_all [order,project,compare_projection]
  · split at hit
    · rename_i ok
      obtain ⟨d,h⟩ := (reconstructs_iff ..).mp ok
      exact (orders (h a (by simp)) (h b (by simp)) p).trans (Option.some.inj hit)
    · contradiction

/-- If equal complete atomic tables carry different copy flags, even the
entire ancestor path cannot supply the missing provenance. -/
theorem no_depth {a b : CanonicalBranchKey}
    (tie : compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a = .eq)
    (different : duplicateSlots a ≠ duplicateSlots b) (depth : Nat) :
    reconstructs depth [a,b] = false := by
  cases eq : reconstructs depth [a,b] with
  | false => rfl
  | true =>
    obtain ⟨d,h⟩ := (reconstructs_iff ..).mp eq
    exact False.elim (different (tied_slots (h a (by simp)) (h b (by simp)) tie))

def rank? (depth : Nat) (m : RawMolecule) : Rank :=
  RingAlkeneUniformOrder.rank (compare? depth) m

theorem rank_sound {depth m hist a b o} (ok : rank? depth m hist a b = some o) (p : Policy) :
    pair (completion p compareCanonicalBranchKeys) m hist a b = some o :=
  rank_ok (comparison_sound depth p) ok

theorem bond_sound {depth m f l r z} (ok : bond (rank? depth m) f l r = some z) (p : Policy) :
    bond (pair (completion p compareCanonicalBranchKeys) m) f l r = some z :=
  bond_ok (comparison_sound depth p) ok

end TetraStereo.Engine.RingRationalLeaves
assert_kernel_only TetraStereo.Engine.RingRationalLeaves.inference_complete
assert_kernel_only TetraStereo.Engine.RingRationalLeaves.rank_sound
assert_kernel_only TetraStereo.Engine.RingRationalLeaves.no_depth
assert_kernel_only TetraStereo.Engine.RingRationalLeaves.bond_sound
