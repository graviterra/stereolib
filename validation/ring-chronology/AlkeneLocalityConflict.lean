import TetraStereo.Engine.RingAlkeneLocality

/-! Two definitions of ligand locality give incompatible answers on admitted
carbon rings. All observations below are constitution-only, independent of E/Z. -/
namespace AlkeneLocalityConflict
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneLocality

/-- Ring 0=1-...-(r-1)-0. The pendant reaches a quaternary carbon on
sphere r−1 and three terminal methyl carbons on sphere r. -/
private def exampleSite (r : Nat) (fluorinate : Bool) : Site := Id.run do
  let hub := 2*r-2
  let cycle := (List.range r).map fun i =>
    (⟨i,(i+1)%r,if i == 0 then .double else .single⟩ : RawBond)
  let tail := (List.range (r-1)).map fun i =>
    (⟨if i == 0 then 0 else r+i-1,r+i,.single⟩ : RawBond)
  let ends := (List.range 3).map fun i => (⟨hub,hub+1+i,.single⟩ : RawBond)
  let carbons := hub+4
  let parents := (List.range carbons).flatMap fun i =>
    List.replicate (if i == 0 || i == hub then 0 else if i == 1 then 1 else if hub < i then 3 else 2) i
  let atoms := List.replicate carbons (.aliphatic .C) ++ parents.map fun i =>
    AtomSpec.aliphatic (if fluorinate && i == 1 then .F else .H)
  let bonds := parents.zipIdx.map fun (i,j) => (⟨i,carbons+j,.single⟩ : RawBond)
  return ⟨{atoms,bonds := cycle ++ tail ++ ends ++ bonds},0,1,r-1,r⟩

private def admitted (s : Site) : Bool :=
  RingAlkeneConfiguration.supported s.mol && ((RingAlkeneConfiguration.frame? s.mol s.near s.far).any
    fun f => f.val.leftRing == s.ring && f.val.leftOther == s.pendant)

private theorem admitted_sound {s : Site} (ok : admitted s = true) : s.Admitted := by
  obtain ⟨hs,hf⟩ := Bool.and_eq_true_iff.mp ok
  cases h : RingAlkeneConfiguration.frame? s.mol s.near s.far with
  | none => simp [h] at hf
  | some f =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (by simpa only [h,Option.any_some] using hf)
    exact ⟨hs,f.val,by simp [h],eq_of_beq a,eq_of_beq b⟩

/-- A strict order from any safe finite sphere must be respected. Only
the stated integer-atomic-number model is quantified over. -/
def RespectsEarlySpheres (rank : Site → Option Ordering) : Prop :=
  ∀ s, s.Admitted → ∀ d o, beforeReturnOrder? s d = some o → rank s = some o

def RespectsDetachedPairs (rank : Site → Option Ordering) : Prop :=
  ∀ s t, s.Admitted → t.Admitted → (detached? s).isSome = true →
    detached? s = detached? t → rank s = rank t

private def checkPair (r : Nat) : Bool :=
  let h := exampleSite r false
  let f := exampleSite r true
  admitted h && admitted f && (detached? h).isSome && detached? h == detached? f &&
    (List.range (r-1)).all (fun d =>
      beforeReturnComparison? h d == some .eq && beforeReturnComparison? f d == some .eq) &&
    beforeReturnOrder? h (r-1) == some .lt && beforeReturnOrder? f (r-1) == some .gt

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-- Deciding sphere VIII in a cyclooctene. All seven preceding spheres
tie. At the opposite endpoint [C,C,H] loses to [C,C,C], while [F,C,C]
wins. Both complete detached arm tables are unchanged. -/
theorem eight_member_witness : checkPair 8 = true := by decide +kernel

/-- No deterministic ranker, even one outside the five implemented models
or one allowed to abstain, can meet both strict requirements on all inputs. -/
theorem incompatible (rank : Site → Option Ordering) :
    ¬ (RespectsEarlySpheres rank ∧ RespectsDetachedPairs rank) := by
  rintro ⟨early,cut⟩
  have facts := eight_member_witness
  simp only [checkPair,Bool.and_eq_true,beq_iff_eq] at facts
  obtain ⟨⟨⟨⟨⟨⟨hh,hf⟩,formed⟩,same⟩,_⟩,low⟩,high⟩ := facts
  have h := admitted_sound hh
  have f := admitted_sound hf
  have eq := cut _ _ h f formed same
  rw [early _ h _ _ low,early _ f _ _ high] at eq
  contradiction

/-- Hold the ring-side rays cis in both molecules. At the far end, F also
reverses the local priority. Compute both ends so the near-end conflict
is not mistaken for a change of the complete descriptor. -/
private def cisReadings? (fluorinate : Bool) : Option (AlkeneEZ × AlkeneEZ) := do
  let s := exampleSite 8 fluorinate
  let frame := (← RingAlkeneConfiguration.frame? s.mol s.near s.far).val
  let t : Site := ⟨s.mol,s.far,s.near,frame.rightRing,frame.rightOther⟩
  let label := fun (l r : Ordering) =>
    RingEndocyclicClosure.descriptor true (l == .gt) (r == .gt)
  let l ← beforeReturnOrder? s 7
  let r ← beforeReturnOrder? t 0
  let ld ← RingAlkeneLocality.order? .wholeBond true s
  let rd ← RingAlkeneLocality.order? .wholeBond false t
  guard (ld != .eq && rd != .eq)
  return (label l r,label ld rd)

theorem cis_H_and_F :
    cisReadings? false = some (.E,.E) ∧ cisReadings? true = some (.E,.Z) := by decide +kernel

-- Exercise the same intervention and first-difference prediction at each ring size.
#guard (List.range' 3 14).all checkPair

end AlkeneLocalityConflict
assert_kernel_only AlkeneLocalityConflict.eight_member_witness
assert_kernel_only AlkeneLocalityConflict.incompatible
assert_kernel_only AlkeneLocalityConflict.cis_H_and_F
