import TetraStereo.Combinatorics.UniversalMolPortFull
import TetraStereo.Combinatorics.UniversalMolPortMeter
import TetraStereo.Combinatorics.UniversalMolPortSchedule
import TetraStereo.Combinatorics.UniversalMolPortReconstruction

/-!
# A finite reference comparison that returns a distinguishing observation

The caller supplies all signed letters and a duplicate-free list of
states. The scan charges both machines for every test including the
skipped suffix. Schedule generation and validation of supplied tables
are separate from this scan bound. The full schedule may be enormous.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

open HexagonCage.Runtime
variable {I A : Type} [DecidableEq I]

def difference (sites : List I) (p q : System A I) (ws : List (Word A)) : Meter Bool :=
  (countM sites p ws).both (countM sites q ws) fun x y => decide (x ≠ y)

def scan (sites : List I) (p q : System A I) (ts : List (List (Word A))) :=
  first ts (difference sites p q)

def witness (letters : List (A × Bool)) (sites : List I) (k : ℕ) (p q : System A I) :=
  (scan sites p q (schedule letters sites.length k)).out

theorem scan_cost (letters : List (A × Bool)) (allLetters : ∀ a, a ∈ letters)
    (sites : List I) (p q : System A I) (k : ℕ) :
    (scan sites p q (schedule letters sites.length k)).steps ≤
      loop (schedule letters sites.length k).length
        (2 * (1 + sites.length * (2 * (k * (2 * sites.length^2)) + 3*k + 4)) + 1) := by
  apply cells_le le_rfl
  intro ws mem
  obtain ⟨m,l⟩ := (scheduled letters allLetters _ _ _).mp mem
  have len : ∀ w ∈ ws, w.length ≤ 2 * sites.length^2 := fun w e => (l w e).le
  have a := countM_bounded sites p ws m len
  have b := countM_bounded sites q ws m len
  simp only [difference,Meter.both]
  omega

variable [Fintype I] (letters : List (A × Bool)) (sites : List I) (p q : System A I)
    (k : ℕ) (full : ∀ a, a ∈ letters) (allSites : ∀ i, i ∈ sites) (nd : sites.Nodup)

include full allSites nd in
theorem witness_none (bound : PartialSufficient I k) :
    witness letters sites k p q = none ↔
      ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) := by
  have h : sites.length = Fintype.card I := by
    rw [← List.toFinset_card_of_nodup nd,← Finset.card_univ]
    congr 1
    ext i
    simp [allSites]
  rw [← bound.bounded]
  simp only [witness,scan,first,List.find?_eq_none,h,scheduled letters full,difference,
    Meter.both,countM_out,count_eq sites p _ allSites nd,count_eq sites q _ allSites nd,
    decide_eq_true_eq,ne_eq,not_not]

include full allSites nd in
theorem witness_some {ws : List (Word A)} (e : witness letters sites k p q = some ws) :
    Joint.Short (Fintype.card I) k ws ∧ trace p ws ≠ trace q ws := by
  unfold witness scan first at e
  have mem := List.mem_of_find?_eq_some e
  have ne := List.find?_some e
  have h : sites.length = Fintype.card I := by
    rw [← List.toFinset_card_of_nodup nd,← Finset.card_univ]
    congr 1
    ext i
    simp [allSites]
  rw [h] at mem
  exact ⟨(scheduled letters full _ _ _).mp mem,by
    simpa only [difference,Meter.both,countM_out,count_eq sites p _ allSites nd,
      count_eq sites q _ allSites nd,decide_eq_true_eq] using ne⟩

assert_kernel_only scan_cost
assert_kernel_only witness_none
assert_kernel_only witness_some
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

