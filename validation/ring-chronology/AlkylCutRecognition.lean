import AlkylCutLength
import FluoroalkylCut

/-! Discover alkyl length from an occurrence tree and certify the corresponding
finite-depth comparison on the two competing donor branches. -/
namespace AlkylCutRecognition
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingEndocyclicCoreCut RingRationalLigand
open MethyleneOpening OpeningPriorityCertificate AlkylCutLength FluoroalkylCut
open private isH from MethyleneOpening
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary

private def terminal (m : RawMolecule) : Tree → Bool
  | .node a cs => m.atomZAt a == 6 && cs.length == 3 && cs.all (isH m)

def hasShape (m : RawMolecule) (t : Tree) (k : Nat) := ((peel? m k t).map (terminal m)).getD false

theorem matches_iff {m t k} : hasShape m t k = true ↔ Alkyl m k t := by
  constructor
  · intro hit
    cases e : peel? m k t with
    | none => simp [hasShape,e] at hit
    | some tip =>
      obtain ⟨a,cs⟩ := tip
      simp [hasShape,e,terminal] at hit
      obtain ⟨⟨z,len⟩,all⟩ := hit
      rcases cs with _|⟨h,_|⟨i,_|⟨j,cs⟩⟩⟩ <;> simp only [List.length_nil,List.length_cons] at len <;> try omega
      have empty : cs = [] := List.length_eq_zero_iff.mp (by omega)
      subst cs
      exact ⟨a,_,h,i,j,e,z,List.Perm.refl _,all _ (by simp),all _ (by simp),all _ (by simp)⟩
  · rintro ⟨a,cs,h,i,j,e,z,perm,hh,hi,hj⟩
    have len := perm.length_eq
    have all (v) (hv : v ∈ cs) : isH m v = true := by
      have mem := perm.mem_iff.mp hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl <;> assumption
    simpa [hasShape,e,terminal,z,len] using all

theorem unique {m k l t} (a : Alkyl m k t) (b : Alkyl m l t) : k = l := by
  have h := compare_lengths a b (max k l+1)
  have eq : compareTable (nuclear m (max k l+1) t) (nuclear m (max k l+1) t) = .eq :=
    (compareSparseCanonicalLayers_rat_eq_iff _ _).mpr rfl
  rw [eq,if_neg (by omega)] at h
  exact compare_eq_iff_eq.mp h.symm

/-- The scan bound counts methylene spacers. The reported length counts
those spacers and the terminal carbon. -/
def length? (m : RawMolecule) (t : Tree) (bound : Nat) :=
  ((List.range (bound+1)).find? (hasShape m t)).map Nat.succ

theorem length_iff {m t bound k} : length? m t bound = some (k+1) ↔ k ≤ bound ∧ Alkyl m k t := by
  constructor
  · intro h
    obtain ⟨i,found,eq⟩ := Option.map_eq_some_iff.mp h
    have same : i = k := Nat.succ.inj eq
    subst i
    exact ⟨by have := List.mem_range.mp (List.mem_of_find?_eq_some found); omega,
      matches_iff.mp (List.find?_some found)⟩
  · rintro ⟨le,shape⟩
    obtain ⟨i,found⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
      ⟨k,List.mem_range.mpr (by omega),matches_iff.mpr shape⟩ :
        ((List.range (bound+1)).find? (hasShape m t)).isSome)
    have eq := unique (matches_iff.mp (List.find?_some found)) shape
    simp [length?,found,eq]

private def selected? (t : CanonicalSourceTree) (id : Nat) := do
  let [v] := (children t).filter (fun u => (source u).atom == id) | none
  return forwardTree v

/-- Follow the two physical neighbours from the same donor root. -/
def pair? (m : RawMolecule) (r s : Nat) := do
  let t ← RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 0)
  return (← selected? t r, ← selected? t s)

def lengths? (m : RawMolecule) (r s bound : Nat) := do
  let (a,b) ← pair? m r s
  return (← length? m a bound, ← length? m b bound)

theorem detected {m r s bound k l} (hit : lengths? m r s bound = some (k+1,l+1)) :
    ∃ a b, pair? m r s = some (a,b) ∧ ∀ d, compareTable (nuclear m d a) (nuclear m d b) =
      if d ≤ min k l then .eq else compare k l := by
  obtain ⟨⟨a,b⟩,pair,next⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨u,ha,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨v,hb,eq⟩ := Option.bind_eq_some_iff.mp next
  rcases Option.some.inj eq with ⟨⟩
  exact ⟨a,b,pair,compare_lengths (length_iff.mp ha).2 (length_iff.mp hb).2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cut_lengths (j : Fin 5) :
    lengths? (opened j) 1 8 5 = some (j.val+2,4) := by fin_cases j <;> decide +kernel

/-- Every cutoff on every written opening, including a persistent exact
tie on the middle cut at all observable depths. -/
theorem five_horizons (j : Fin 5) :
    ∃ a b, pair? (opened j) 1 8 = some (a,b) ∧ ∀ d,
      compareTable (nuclear (opened j) d a) (nuclear (opened j) d b) =
      if d ≤ min (j.val+1) 3 then .eq else compare (j.val+1) 3 :=
  detected (cut_lengths j)

end AlkylCutRecognition
assert_kernel_only AlkylCutRecognition.length_iff
assert_kernel_only AlkylCutRecognition.five_horizons
