import TetraStereo.Combinatorics.UniversalMolResonancePhaseEnvelope

/-!
# Field intervals when adjacent crossing fields are ordered

Each interval is closed so that adjacent phases coexist at a boundary.
If two successive crossing fields coincide, the intermediate interval
is a single point. The first crossing may have negative signed field.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

theorem plateau_zero (e : Fin 4 → ℝ) (B : ℝ)
    (a : e 1 - e 0 ≤ e 2 - e 1) (b : e 2 - e 1 ≤ e 3 - e 2) :
    Wins e B 0 ↔ |B| ≤ e 1 - e 0 := by
  rw [wins_zero]
  exact ⟨fun h => h.1, fun h => ⟨h,by linarith,by linarith⟩⟩

theorem plateau_one (e : Fin 4 → ℝ) (B : ℝ)
    (_a : e 1 - e 0 ≤ e 2 - e 1) (b : e 2 - e 1 ≤ e 3 - e 2) :
    Wins e B 1 ↔ e 1 - e 0 ≤ |B| ∧ |B| ≤ e 2 - e 1 := by
  rw [wins_one]
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,by linarith [h.2]⟩⟩

theorem plateau_two (e : Fin 4 → ℝ) (B : ℝ)
    (a : e 1 - e 0 ≤ e 2 - e 1) (_b : e 2 - e 1 ≤ e 3 - e 2) :
    Wins e B 2 ↔ e 2 - e 1 ≤ |B| ∧ |B| ≤ e 3 - e 2 := by
  rw [wins_two]
  exact ⟨fun h => h.2, fun h => ⟨by linarith [h.1],h⟩⟩

theorem plateau_three (e : Fin 4 → ℝ) (B : ℝ)
    (a : e 1 - e 0 ≤ e 2 - e 1) (b : e 2 - e 1 ≤ e 3 - e 2) :
    Wins e B 3 ↔ e 3 - e 2 ≤ |B| := by
  rw [wins_three]
  exact ⟨fun h => h.2.2, fun h => ⟨by linarith,by linarith,h⟩⟩

assert_kernel_only plateau_zero
assert_kernel_only plateau_one
assert_kernel_only plateau_two
assert_kernel_only plateau_three
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
