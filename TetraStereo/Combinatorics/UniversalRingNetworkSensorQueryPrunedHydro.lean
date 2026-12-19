import TetraStereo.Combinatorics.UniversalRingNetworkSensorQueryPrunedFast
import TetraStereo.Combinatorics.UniversalRingNetworkQuinolAction

/-!
# Four-permutation hydroquinone replay

The supplied list is certified by graph rigidity, independently of any
coordinates. The successful fast-path guard below only evaluates the
short list and rational table comparisons. The full quantifier elimination
decision for the same input is proved equal, never evaluated.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery.Hydro
open HexagonStrip Universal Equiv Quinol Quinol.Role

def atoms : List Site :=
  [false,true].flatMap fun e =>
    [ipso,oxy,tail,flank false,flank true,ringH false,ringH true].map (e,·)

def pool : List (Perm Site) := [1,A,B,AB]

theorem full : ∀ i, i ∈ atoms := by decide

theorem cover (g : Perm Site) (h : candidate Bond g) : g ∈ pool := by
  simpa [pool] using (four g).mp h.2

theorem complete (extra : Formula (Site × Site)) (bank : List ℚ) (r : ℚ)
    (hr : 0 ≤ r) (D : Site × Site → ℚ) :
    prunedCheck atoms Bond extra bank r pool D = survivalCheck atoms Bond extra bank r D :=
  pruned_eq atoms Bond extra bank r pool full cover hr D

/-- Integer dimensions of the symmetric model with both OH hydrogens
above the aromatic plane. Units are hundredths of an ångström. -/
private def height (i : Site) : ℤ := if i.2 = tail then 64 else 0

private def entry (i j : Site) : ℤ :=
  (axis i - axis j)^2 + 3 * (across i.2 - across j.2)^2 + 2 * (height i - height j)^2

def reference (x : Site × Site) : ℚ := entry x.1 x.2

private theorem entry_eq (i j : Site) : table refPose (i,j) = (entry i j : ℝ) := by
  have u (k : Site) : offset (fun _ => 0) k = 0 := by simp [offset]
  have v (k : Site) : offset (fun _ => 64 * √2) k = (height k : ℝ) * √2 := by
    by_cases e : k.2 = tail <;> simp [offset,height,e]
  rw [refPose,coord,u,u,v,v,add_zero,add_zero,← sub_mul,← sub_mul,mul_pow,mul_pow]
  norm_num [entry]
  ring

theorem reference_eq : (fun ij => (reference ij : ℝ)) = table refPose := by
  funext ⟨i,j⟩
  simp [entry_eq,reference]

/-- The threshold is 8.41 Å² (distance 2.90 Å), and the error bound is
0.30 Å² on each ordered squared-distance reading. -/
theorem clearance : slack (table refPose) [84100] 3000 := by
  have h : ∀ i j : Site, entry i j + 3000 < 84100 ∨ 84100 < entry i j - 3000 := by decide
  intro t e x
  obtain ⟨i,j⟩ := x
  rw [List.mem_singleton] at e
  rw [e,entry_eq]
  exact_mod_cast h i j

theorem fast :
    quickCheck atoms Bond pool reference = survivalCheck atoms Bond .top [84100] 3000 reference :=
  quick_eq atoms Bond [84100] 3000 pool full cover reference (by norm_num)
    (pose_injective _ _) reference_eq clearance
    (show Leaf Bond (false,tail) (false,oxy) by unfold Leaf; decide) (by decide)

theorem replay : survivalCheck atoms Bond .top [84100] 3000 reference = true := by
  rw [← fast,quick_iff atoms Bond pool full cover,reference_eq]
  exact ⟨A,⟨by decide,(four _).mpr (.inr (.inl rfl))⟩,
    ((candidates_iff A).mpr (.inr (.inl rfl))).2⟩

#guard (shortlist atoms Bond pool).length == 3
#guard quickCheck atoms Bond pool reference

assert_kernel_only full
assert_kernel_only cover
assert_kernel_only complete
assert_kernel_only reference_eq
assert_kernel_only clearance
assert_kernel_only fast
assert_kernel_only replay
end TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery.Hydro
