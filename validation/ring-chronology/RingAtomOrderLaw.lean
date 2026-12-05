import RingLigandExchange
import CyclicOximeStemPrediction

namespace RingAtomOrderLaw
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingMonoalkeneReport.Exocyclic
open CyclicOximeFaceExchange
open private atomOrder? from TetraStereo.Engine.RingCyclicOxime
open private asymmetric atom_sorted from CyclicOximeFaceExchange
open private atom_physical from CyclicOximeCorrelation
open private compiled_first first_wins from TetraStereo.Examples.CumuleneRingEndRank
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
private local instance : Std.TransCmp compareCanonicalBranchKeys :=
  TetraStereo.Examples.CanonicalBranchNaturality.compareCanonicalBranchKeys_transCmp

theorem ligand {m : RawMolecule} (ok : m.StereochemicalAdmissible) (val : m.ValenceOK)
    (iso : m.localizedMancudeEdges = []) {d a} (bound : d < m.atomCount) (bond : 0 < m.bondOrder d a) :
    ∃ k, RingMonoalkeneReport.key? m d a = some k ∧ ∃ rest, k.rule1a = [([],⟨m.atomZAt a,1⟩)] :: rest := by
  have ne : a ≠ d := by rintro rfl; simp [bondOrder] at bond
  have mem := AuthoritativeCIPRule6Scheduler.canonicalRoot_mem_canonicalChildren_of_bondOrder_pos _ d a ne bond
  have width := AuthoritativeCIPValenceBondingNumber.canonicalCenterBondingNumberSix_of_valence m d bound ok.1.1 ok.1.2 val
  obtain ⟨k,b,done⟩ := RingArmPathDomain.complete_descendant bound ok.1.1 width
    (fun _ _ => by simp [mancudeRule1aLabelAuthoritative?,iso,containsUndirectedEdge])
    representedRule1bObservation (fun _ g => RingArmPathDomain.represented_total g) (m.atomCount+1)
    ⟨_,.root,mem⟩ (by omega)
  exact ⟨k,by simp [RingMonoalkeneReport.key?,b,done],compiled_first _ _ _ _ _ _ b⟩

private abbrev Pair := Nat × CanonicalBranchKey
private def before (f : RingFace) (face : Bool) (a b : Pair) :=
  match compareCanonicalBranchKeys a.2 b.2 with
  | .gt => true
  | .lt => false
  | .eq => if face then a.1 == f.armA && b.1 == f.armB else a.1 == f.armB && b.1 == f.armA

private theorem select {m f face ids} (key : Nat → CanonicalBranchKey)
    (read : ∀ a ∈ m.writtenNeighbors f.center, RingMonoalkeneReport.key? m f.center a = some (key a))
    (ab : f.armA ≠ f.armB) (perm : ids.Perm (m.writtenNeighbors f.center))
    (sorted : ids.Pairwise (wins key (if face then f.armA else f.armB) (if face then f.armB else f.armA))) :
    atomOrder? m f face = some ids := by
  let tag := fun a => (a,key a)
  let rel := wins key (if face then f.armA else f.armB) (if face then f.armB else f.armA)
  let ns := m.writtenNeighbors f.center
  let target := ids.map tag
  have keyed (xs : List Nat) (subset : xs ⊆ ns) :
      (xs.mapM (fun a => do return (a,← RingMonoalkeneReport.key? m f.center a))) = some (xs.map tag) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.mapM_cons,ih (List.Subset.trans (List.tail_subset (a::xs)) subset)]
      simp [read a (subset List.mem_cons_self),tag]
  have iff (a b : Nat) : before f face (tag a) (tag b) = true ↔ rel a b := by
    cases face <;> cases cmp : compareCanonicalBranchKeys (key a) (key b) <;> simp [rel,wins,before,tag,cmp]
  let passed := fun row : List Pair => decide (row.Pairwise (fun a b => before f face a b = true))
  have hit : passed target = true := decide_eq_true (List.pairwise_map.mpr (sorted.imp fun h => (iff _ _).mpr h))
  obtain ⟨found,hf⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    ⟨target,List.mem_permutations'.mpr (perm.map tag),hit⟩ : ((ns.map tag).permutations'.find? passed).isSome)
  have successful : atomOrder? m f face = some (found.map Prod.fst) := by
    unfold atomOrder?
    rw [keyed _ (List.Subset.refl ns)]
    exact Option.bind_eq_some_iff.mpr ⟨_,rfl,Option.bind_eq_some_iff.mpr ⟨_,hf,rfl⟩⟩
  let fb := key 0
  have actual := atom_sorted fb successful
  have pe := atom_physical successful
  have ordered : (found.map Prod.fst).Pairwise rel := by
    apply List.Pairwise.imp_of_mem _ actual
    intro a b ha hb
    simp [rel,wins,read a (pe.mem_iff.mp ha),read b (pe.mem_iff.mp hb)]
  have ne : (if face then f.armA else f.armB) ≠ (if face then f.armB else f.armA) := by cases face <;> simp [ab,Ne.symm ab]
  have eqn := LocalizedMarkedTerminalGaugeSwap.sorted_unique rel (asymmetric ne) _ _ (pe.trans perm.symm) ordered sorted
  simpa [eqn] using successful

def predicted (cmp : Ordering) (a b p h : Nat) : Option (List Nat) :=
  match cmp with
  | .gt => some [a,b,p,h]
  | .lt => some [p,a,b,h]
  | .eq => none

/-- A constitutional arm exchange leaves precisely one comparison for
the final order. A third tied carbon forces an actual failed read. -/
theorem final_order {m f} (face : Bool) (key : Nat → CanonicalBranchKey)
    (read : ∀ a ∈ m.writtenNeighbors f.center, RingMonoalkeneReport.key? m f.center a = some (key a))
    (ns : (m.writtenNeighbors f.center).Perm [f.armA,f.armB,f.alkyl,f.hydrogen])
    (nd : [f.armA,f.armB,f.alkyl,f.hydrogen].Nodup)
    (tie : compareCanonicalBranchKeys (key f.armA) (key f.armB) = .eq)
    (ah : compareCanonicalBranchKeys (key f.armA) (key f.hydrogen) = .gt)
    (ph : compareCanonicalBranchKeys (key f.alkyl) (key f.hydrogen) = .gt) :
    atomOrder? m f face = predicted (compareCanonicalBranchKeys (key f.armA) (key f.alkyl))
      (if face then f.armA else f.armB) (if face then f.armB else f.armA) f.alkyl f.hydrogen := by
  let a := f.armA
  let b := f.armB
  let p := f.alkyl
  let h := f.hydrogen
  have ne := nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at ne
  have ab := ne.1.1
  have bh : compareCanonicalBranchKeys (key f.armB) (key f.hydrogen) = .gt := (Std.TransCmp.congr_left (c := key h) tie).symm.trans ah
  have flipped := Std.OrientedCmp.eq_symm tie
  have swap := List.Perm.swap a b [p,h]
  have blockP (u v : Nat) := (List.perm_middle (a := p) (l₁ := [u,v]) (l₂ := [h])).symm
  cases cmp : compareCanonicalBranchKeys (key f.armA) (key f.alkyl) with
  | gt =>
    have bp : compareCanonicalBranchKeys (key f.armB) (key f.alkyl) = .gt := (Std.TransCmp.congr_left (c := key p) tie).symm.trans cmp
    cases face
    · apply select key read ab (swap.trans ns.symm)
      simp [a,b,p,h,wins,bh,ah,ph,flipped,cmp,bp]
    · apply select key read ab ns.symm
      simp [wins,bh,ah,ph,tie,cmp,bp]
  | lt =>
    have pa := Std.OrientedCmp.gt_of_lt cmp
    have pb : compareCanonicalBranchKeys (key f.alkyl) (key f.armB) = .gt := (Std.TransCmp.congr_right (a := key p) tie).symm.trans pa
    cases face
    · apply select key read ab ((blockP b a).trans (swap.trans ns.symm))
      simp [a,b,p,h,wins,bh,ah,ph,flipped,pa,pb]
    · apply select key read ab ((blockP a b).trans ns.symm)
      simp [a,b,p,h,wins,bh,ah,ph,tie,pa,pb]
  | eq =>
    change atomOrder? m f face = none
    cases run : atomOrder? m f face with
    | none => rfl
    | some ids =>
      have pe := (atom_physical run).trans ns
      have sorted := atom_sorted (key 0) run
      have ordered : ids.Pairwise (wins key (if face then a else b) (if face then b else a)) := by
        apply List.Pairwise.imp_of_mem _ sorted
        intro u v hu hv
        simp [a,b,wins,read u ((atom_physical run).mem_iff.mp hu),read v ((atom_physical run).mem_iff.mp hv)]
      have conflict := Std.OrientedCmp.eq_symm cmp
      let W := wins key (if face then a else b) (if face then b else a)
      let R := fun x y => x = y ∨ W x y ∨ W y x
      have sym : Symmetric R := fun _ _ h => by rcases h with h|h|h; exact Or.inl h.symm; tauto; tauto
      have all := List.Pairwise.forall_of_forall sym (fun x _ => Or.inl (rfl : x=x))
        (ordered.imp (fun h => Or.inr (Or.inl h) : ∀ {x y}, W x y → R x y))
      have bad := @all a (pe.mem_iff.mpr (by simp [a])) p (pe.mem_iff.mpr (by simp [p]))
      cases face <;> simp_all [R,W,wins,a,b,p]

end RingAtomOrderLaw
assert_kernel_only RingAtomOrderLaw.final_order
