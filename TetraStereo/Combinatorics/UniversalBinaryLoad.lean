import TetraStereo.Combinatorics.UniversalBinaryLoadPorts
import TetraStereo.Combinatorics.UniversalBinaryWidth

/-!
# Gate-metered loading of arbitrarily many observations at a fixed key

A row has a supplied address bit for each key. The encoding below
specifies a canonical one-hot address, including the shared distance
key for bond and nonbond rows. The circuit receives the resulting bit
and two endpoint slots. It never compares atom labels or rational
numbers outside the Boolean operations on these wires.

The circuit combines rows from the tail first, matching the order of
the mathematical interval fold. A disabled row costs exactly the same
number of gates as an enabled one. Any number of repetitions is allowed.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime UniversalStereo UniversalCarbon

def load (B : ℕ) (rs : List Load.Row) : Meter (Port → Fraction) :=
  let z := Load.scan B rs
  let v := Load.publish B z.out
  ⟨v.out, z.steps + v.steps⟩

def loadCost (B m : ℕ) := m * (2 * Load.slotCost B + 1) + 60 * B

theorem loadCost_bound (B m : ℕ) :
    loadCost B m ≤ 10000*(m+1)*(B+1)*(B+1) := by
  have h := Nat.mul_le_mul_left m (Load.slotCost_bound B)
  unfold loadCost
  linarith only [h, Nat.zero_le B, Nat.zero_le m, Nat.zero_le (B*B),
    Nat.zero_le (m*B), Nat.zero_le (m*B*B)]

variable {I : Type} [DecidableEq I]

/-- Input layout. The address and both padded values are external inputs. -/
def row (B : ℕ) (k c : Constraint I) : Load.Row :=
  Load.raw B (decide (key c = k)) (band c)

namespace Load

theorem scan_spec (cs : List (Constraint I)) (k : Constraint I) {B : ℕ}
    (h : InputWidth B cs) :
    (scan B (cs.map (row B k))).out =
      state B (!(buckets cs k).isEmpty) (tight (buckets cs k)) ∧
    (scan B (cs.map (row B k))).steps = cs.length * (2 * slotCost B + 1) := by
  induction cs with
  | nil => exact ⟨rfl, by simp [scan]⟩
  | cons c cs ih =>
    have hd : InputWidth B cs :=
      ⟨h.1, fun d m => h.2 d (List.mem_cons_of_mem c m)⟩
    have ha : Capped B (band c) := h.2 c (by simp)
    have hb : Capped B (tight (buckets cs k)) := by
      apply tight_width h.1
      intro b m
      obtain ⟨d,hd',_,rfl⟩ := (buckets_mem _ _ _).mp m
      exact hd.2 d hd'
    obtain ⟨out, steps⟩ := ih hd
    simp only [List.map_cons, scan, out, steps, row, tick_out _ _ ha hb,
      tick_steps _ _ ha hb, List.length_cons, Nat.succ_mul, and_true]
    by_cases e : key c = k
    · simp [buckets, e, tight]
    simp [buckets, e]

end Load

theorem load_spec (cs : List (Constraint I)) (k : Constraint I) {B : ℕ}
    (h : InputWidth B cs) :
    (∀ p, (load B (cs.map (row B k))).out p =
      (Fraction.encode (entry (buckets cs k) p)).pad B) ∧
    (load B (cs.map (row B k))).steps = loadCost B cs.length := by
  obtain ⟨out, steps⟩ := Load.scan_spec cs k h
  simp only [load, out, steps, Load.publish_steps h.1, loadCost, and_true]
  exact Load.publish_out h.1 (buckets cs k)

assert_kernel_only loadCost_bound
assert_kernel_only Load.scan_spec
assert_kernel_only load_spec

end TetraStereo.Combinatorics.Universal.Binary
