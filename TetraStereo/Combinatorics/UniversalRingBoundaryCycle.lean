import TetraStereo.Combinatorics.UniversalRingBoundaryRotation
import TetraStereo.Combinatorics.UniversalRingBoundaryWindow
import TetraStereo.Combinatorics.UniversalMolMirrorCycle

/-!
# Exhaustive harmonic criterion on any marked cycle of length at least three

Nonzero bond colors indicate precisely the adjacent pairs. Colors can
split either the sites or the bonds into arbitrary classes. A registration
of all Fourier channels with one reversal, or a common nonzero period,
is equivalent to a nonidentity spatial permutation. No prespecified
symmetry of the colors is required.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Scan
open Universal.Choice.Orbit Equiv HexagonStrip Fin.NatCast
noncomputable section

variable {n : ℕ} [NeZero n]

def ringSweep (n : ℕ) [NeZero n] : Sweep n (Fin n) where
  step j := Equiv.addLeft ((ZMod.finEquiv n).symm j)
  zero i := by simp
  add a b i := by simp
  base := Equiv.neg _

theorem ring_candidate (k : ZMod n) (i : Fin n) :
    candidate (ringSweep n) k i = (ZMod.finEquiv n).symm k - i := by
  simp [candidate, ringSweep, sub_eq_add_neg, add_comm]

theorem reversal_ne (hn : 3 ≤ n) (k : ZMod n) : candidate (ringSweep n) k ≠ 1 := by
  intro h
  have e (i : Fin n) : (ZMod.finEquiv n).symm k - i = i :=
    (ring_candidate k i).symm.trans (by rw [h]; rfl)
  have z : (ZMod.finEquiv n).symm k = 0 := by simpa using e 0
  have neg : -(1 : Fin n) = 1 := by simpa [z] using e 1
  have two : (1 : Fin n) + 1 = 0 := by
    calc
      _ = -1 + 1 := congrArg (· + 1) neg.symm
      _ = 0 := neg_add_cancel _
  have two' := congrArg (ZMod.finEquiv n) two
  rw [map_add, map_one, map_zero] at two'
  have dvd := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa [one_add_one_eq_two] using two')
  exact (by omega : ¬ n ≤ 2) (Nat.le_of_dvd (by decide) dvd)

theorem shift_ne {k : ZMod n} (hk : k ≠ 0) : (ringSweep n).step k ≠ 1 := by
  intro h
  have e : (ZMod.finEquiv n).symm k = 0 := by
    simpa [ringSweep] using Equiv.congr_fun h 0
  exact hk (by simpa using congrArg (ZMod.finEquiv n) e)

def Skeleton (m : Marking (Fin n)) := ∀ i j, m.bond i j ≠ 0 ↔ i+1 = j ∨ j+1 = i

def signal (m : Marking (Fin n)) (D : Table (Fin n)) (P : Powers n) :=
  passes (ringSweep n) m D P ∨ ∃ k : ZMod n, k ≠ 0 ∧ periodic (ringSweep n) m D k

variable {m : Marking (Fin n)}

theorem cycle_iff (hn : 3 ≤ n) (sk : Skeleton m) (D : Table (Fin n)) (P : Powers n) :
    signal m D P ↔ Symmetric m D := by
  simp only [signal, passes_iff, periodic_iff]
  constructor
  · rintro (⟨k,a,d⟩ | ⟨k,hk,a,d⟩)
    · exact ⟨_,a,reversal_ne hn k,d⟩
    · exact ⟨_,a,shift_ne hk,d⟩
  rintro ⟨g,a,ne,d⟩
  have adj (i j) : UniversalStereo.MolMirror.cycle i j (g i) (g j) = true := by
    apply decide_eq_true
    intro e
    apply (sk _ _).mp
    rw [a.2 i j]
    exact (sk i j).mpr (.inl e)
  rcases UniversalStereo.MolMirror.cycle_maps g adj with f|r
  · right
    have eq : (ringSweep n).step ((ZMod.finEquiv n) (g 0)) = g := by
      ext i : 1
      simpa [ringSweep] using (f i).symm
    refine ⟨(ZMod.finEquiv n) (g 0),fun z => ne ?_,by rw [eq]; exact ⟨a,d⟩⟩
    rw [← eq,z]
    exact Equiv.ext (ringSweep n).zero
  · left
    have eq : candidate (ringSweep n) ((ZMod.finEquiv n) (g 0)) = g := by
      ext i : 1
      simpa [ring_candidate] using (r i).symm
    exact ⟨(ZMod.finEquiv n) (g 0),by rw [eq]; exact ⟨a,d⟩⟩

theorem cycle_window (hn : 3 ≤ n) (sk : Skeleton m) {U : Set (Fin n → V)} (hu : IsOpen U)
    (D : table '' U) (P : Powers n) :
    signal m D.val P ↔ D ∈ frontier {E : table '' U | ¬ Symmetric m E.val} := by
  rw [cycle_iff hn sk,free_frontier m U (by simpa using hn) hu]

assert_kernel_only ring_candidate
assert_kernel_only reversal_ne
assert_kernel_only shift_ne
assert_kernel_only cycle_iff
assert_kernel_only cycle_window

end
end TetraStereo.Combinatorics.RingBoundary.Scan
