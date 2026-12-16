import TetraStereo.Combinatorics.UniversalMolFluxDepthLimit
import TetraStereo.Combinatorics.UniversalMolFluxDepthCubeShape
import Mathlib.RingTheory.Localization.Module

/-!
# Classification of finite sets of depths

The two quantifier orders give the same sharp threshold. Allowing
the available heights to change after each finite instance is seen
does not reduce the bound. In the finite case every universal set
contains a translate of the complete subset-sum set.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth


variable {K : Type} [Fintype K] {d : K → ℝ}

theorem levels_iff (pos : ∀ i, 0 < d i) (inj : Function.Injective d) (n : ℕ) :
    BoundedLevels d n ↔ LinearIndependent ℚ d ∧ 2 ^ Fintype.card K ≤ n := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  constructor
  · intro h
    have li := independent_of_bound pos inj h
    exact ⟨li,(independent_levels_iff d li n).mp h⟩
  exact fun ⟨li,le⟩ => (independent_levels_iff d li n).mpr le

theorem palette_iff (pos : ∀ i, 0 < d i) (inj : Function.Injective d) (P : Finset ℝ) :
    Palette d P ↔ LinearIndependent ℚ d ∧ ∃ b : ℝ, (cube d).image (b + ·) ⊆ P := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  constructor
  · intro h
    have li := independent_of_bound pos inj (h.bounded d)
    exact ⟨li,(palette_iff_translate d li P).mp h⟩
  exact fun ⟨li,sub⟩ => (palette_iff_translate d li P).mpr sub

theorem switch_order (pos : ∀ i, 0 < d i) (inj : Function.Injective d) (n : ℕ) :
    BoundedLevels d n ↔ ∃ P, Palette d P ∧ P.card ≤ n := by
  constructor
  · intro h
    have li := independent_of_bound pos inj h
    exact ⟨_,cube_palette d li,by rw [cube_card d li]; exact ((levels_iff pos inj n).mp h).2⟩
  rintro ⟨P,hP,le⟩ S
  obtain ⟨f,hf,b⟩ := hP.bounded d S
  exact ⟨f,hf,b.trans le⟩

assert_kernel_only levels_iff
assert_kernel_only palette_iff
assert_kernel_only switch_order
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

