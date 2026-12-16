import TetraStereo.Combinatorics.UniversalMolFluxDepthRingGap
import TetraStereo.Combinatorics.UniversalMolFluxDepthRingForce
import TetraStereo.Combinatorics.UniversalMolFluxDepthRingOpt
import TetraStereo.Combinatorics.UniversalMolFluxDepthRingShell
import TetraStereo.Combinatorics.UniversalMolFluxDepthRingInner

/-!
# Exact minimum height count and complete sign criterion for one ring

For n ≥ 3 the first two and last two signs on the left rail are
free. Every intermediate sign must agree. Unit jumps on the other
rail need only respect the two common endpoints. The optimal profile
uses exactly 2n−2 heights, whereas the two-level profile preserves
all bond lengths but crosses itself.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth


namespace Ring
open HexagonStrip
variable {n i j : ℕ} {s t : ℝ} {z : Profile}

theorem clear_iff (hn : 3 ≤ n) (u : units n z) :
    clear n (place n z) ↔ Steady n z := by
  refine ⟨fun c i lo hi => forced_sign u c lo (by omega),?_⟩
  exact fun run => shell hn u (inner hn u run)

theorem simple_iff (hn : 3 ≤ n) : Simple n z ↔ joins n z ∧ units n z ∧ Steady n z := by
  simp only [Simple,closedEnds_iff,spatialBonds_iff]
  exact and_congr_right fun _ => and_congr_right fun u => clear_iff hn u

theorem best_simple (hn : 3 ≤ n) : Simple n (best n) :=
  (simple_iff hn).mpr ⟨best_joins _,best_units hn,best_steady hn⟩

theorem minimum (hn : 3 ≤ n) :
    IsLeast {m : ℕ | ∃ p, Simple n p ∧ (levels n p).card = m} (2*n-2) := by
  refine ⟨⟨_,best_simple hn,best_card hn⟩,?_⟩
  rintro m ⟨w,h,rfl⟩
  exact lower_sharp hn ((simple_iff hn).mp h).2.1 h.2.2

theorem eight :
    IsLeast {m : ℕ | ∃ p, Simple 5 p ∧ (levels 5 p).card = m} 8 :=
  minimum (n := 5) (by decide)

theorem budget_iff (hn : 3 ≤ n) (m : ℕ) :
    (∃ p, Simple n p ∧ (levels n p).card ≤ m) ↔ 2*n-2 ≤ m := by
  refine ⟨?_,fun le => ⟨_,best_simple hn,(best_card hn).le.trans le⟩⟩
  rintro ⟨x,h,b⟩
  exact ((minimum hn).2 ⟨x,h,rfl⟩).trans b

assert_kernel_only clear_iff
assert_kernel_only simple_iff
assert_kernel_only best_simple
assert_kernel_only minimum
assert_kernel_only eight
assert_kernel_only budget_iff
end Ring
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

