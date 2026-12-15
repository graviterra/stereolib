import TetraStereo.Combinatorics.UniversalChoiceProbe
import TetraStereo.Combinatorics.UniversalChoiceDimensionSharp
import TetraStereo.Combinatorics.UniversalChoiceRateMeter

/-! # An exact finite input with an unattained error multiplier

The executable specification and the geometric calculation refer to
the same list of 12 squared-distance observations and one target.
The result is proved compositionally, without evaluating a large
elimination problem during compilation.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Probe
open Cell UniversalStereo Set Dimension.Sharp

theorem works_iff (K : ℝ) : Rate.Works source observations contact K ↔ 11 < K := by
  rw [meaning]
  constructor
  · rintro ⟨_,r,hr,h⟩
    apply (valid_iff K).mp
    exact ⟨r/2,by linarith,fun ε he le p m i => h ε he.le (by linarith) p i m⟩
  intro gt
  obtain ⟨r,hr,h⟩ := uniform K gt
  exact ⟨by linarith,r,hr,fun ε he lt p _ m => h ε he lt.le p m⟩

def run := Rate.optimumM (coordinates atoms) source observations contact

private theorem interpret {m : HexagonCage.Runtime.Meter (Threshold × RootCode)} {n : ℕ}
    (h : Rate.Answer {K | Rate.Works source observations contact K} m.out.1 m.out.2 ∧ m.steps = n) :
    m.out.1 = .unattained ∧ Represents m.out.2 11 ∧ m.steps = n := by
  have eq : {K | Rate.Works source observations contact K} = Ioi 11 := Set.ext works_iff
  rw [eq] at h
  have tag := open_answer h.1
  exact ⟨tag.1,tag.2,h.2⟩

theorem result : run.out.1 = .unattained ∧ Represents run.out.2 11 ∧
    run.steps = Rate.optimumCost (coordinates atoms) source observations contact :=
  interpret (m := run) (n := Rate.optimumCost (coordinates atoms) source observations contact) (Rate.optimumM_spec (coordinates atoms) source observations contact
    (covers_coordinates atoms full))

assert_kernel_only works_iff
assert_kernel_only result
end TetraStereo.Combinatorics.Universal.Choice.Probe
