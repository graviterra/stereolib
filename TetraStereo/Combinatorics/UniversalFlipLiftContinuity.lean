import TetraStereo.KernelOnly
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Continuity of the positive real matrix root including rank changes

The map B ↦ BᵀB is proper since its operator norm equals ‖B‖². Its
range is therefore closed. On this range, squaring has a unique
positive inverse. Closed sets pull back under that inverse to closed
images under the proper map.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Shape

open Set Filter Bornology Metric
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem gramProper :
    IsProperMap (fun B : Matrix n n ℝ => star B * B) := by
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨by fun_prop,?_⟩
  rw [← cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
  simpa only [Function.comp_def,CStarRing.norm_star_mul_self,pow_two] using
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      (tendsto_norm_cobounded_atTop (E := Matrix n n ℝ))

theorem continuous_psd_sqrt {X : Type} [TopologicalSpace X]
    (A : X → Matrix n n ℝ) (cont : Continuous A) (pos : ∀ t, (A t).PosSemidef) :
    Continuous (fun t => CFC.sqrt (A t)) := by
  let f := fun B : Matrix n n ℝ => star B * B
  have proper : IsProperMap f := gramProper
  have cone (B : Matrix n n ℝ) : B ∈ range f ↔ 0 ≤ B := by
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
    exact exists_congr fun _ => eq_comm
  rw [continuous_iff_isClosed]
  intro s hs
  have eq : (fun t => CFC.sqrt (A t)) ⁻¹' s = A ⁻¹' (f '' (s ∩ range f)) := by
    ext t
    constructor
    · intro h
      have hp := CFC.sqrt_nonneg (A t)
      refine ⟨_,⟨h,(cone _).mpr hp⟩,?_⟩
      change star (CFC.sqrt (A t)) * CFC.sqrt (A t) = A t
      rw [hp.isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ (pos t).nonneg]
    · rintro ⟨B,⟨hb,hb'⟩,he⟩
      have hp := (cone B).mp hb'
      change CFC.sqrt (A t) ∈ s
      rw [(CFC.sqrt_eq_iff _ _ (pos t).nonneg hp).mpr ?_]
      · exact hb
      · change star B * B = A t at he
        rwa [hp.isSelfAdjoint.star_eq] at he
  rw [eq]
  exact (proper.isClosedMap _ (hs.inter proper.isClosed_range)).preimage cont

assert_kernel_only continuous_psd_sqrt

end TetraStereo.Combinatorics.UniversalStereo.Shape
