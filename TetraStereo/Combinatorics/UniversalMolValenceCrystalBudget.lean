import TetraStereo.Combinatorics.UniversalMolValenceCrystalReplay
import TetraStereo.Combinatorics.UniversalMolValenceRing

/-!
# The measured ring with an explicit neutral sulfoxide budget

The site at index 1 uses the neutral S=O convention, with one lone
pair and total bond order four. We count formal matching choices.
They need not correspond to different measurable states.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Crystal
open OneCenter HexagonStrip
open MolQuery (expanded)

def budget : Lewis.Profile := #[none,some { slots := 5 }]

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

theorem default_count : Lewis.inspect (source false false) = some (false,0) := by
  decide +kernel

theorem budget_count : Lewis.inspect (source false false) budget = some (true,4) := by
  decide +kernel

/-- Distinctness is checked after forgetting the bond metadata. -/
def keys (m : RawMolecule) :=
  (Lewis.choices budget m).map fun ds => ds.map RawBond.edgeKey

def separate : Bool :=
  match parseAndNormalizeOpenSMILESCertified (source false false) with
  | .error _ => false
  | .ok c => decide (keys (expanded c)).Nodup

theorem no_repeats : separate = true := by decide +kernel

theorem joint {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {s t : Fin 4 → V} (hs : Box s) (ht : Carbon.Box t)
    {p : ℕ → V} (hp : Matches p (cartesian a b c s) (cartesian a b c t)) :
    ∃ cert, parseAndNormalizeOpenSMILESCertified (source false false) = .ok cert ∧
      let m := expanded cert
      m.atomCount = 41 ∧ Frame.Holds m (fun i => p i.val) ∧
      (¬ ∃ ds ls, Lewis.Allocation #[] m ds ls) ∧
      (Lewis.choices budget m).length = 4 ∧ (keys m).Nodup ∧
      ∃ ds ls, Lewis.Allocation budget m ds ls := by
  obtain ⟨cert,parse,n,parity⟩ := replay ha hb hc hs ht hp false false
  have bl := budget_count
  have d := default_count
  simp only [Lewis.inspect,parse,Option.some.injEq,Prod.mk.injEq] at bl d
  have nd := no_repeats
  simp only [separate,parse,decide_eq_true_eq] at nd
  refine ⟨cert,parse,n,parity.mpr ⟨rfl,rfl⟩,?_,bl.2,nd,?_⟩
  · rintro ⟨ds,ls,ok⟩
    have mem := (Lewis.choices_iff ..).mpr ⟨ls,ok⟩
    rw [List.length_eq_zero_iff.mp d.2] at mem
    contradiction
  obtain ⟨ds,mem⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
    (show 0 < (Lewis.choices budget (expanded cert)).length by rw [bl.2]; decide))
  exact ⟨ds,(Lewis.choices_iff ..).mp mem⟩

assert_kernel_only default_count
assert_kernel_only budget_count
assert_kernel_only no_repeats
assert_kernel_only joint
end TetraStereo.Combinatorics.UniversalStereo.Valence.Crystal
