import TetraStereo.Combinatorics.UniversalMolClarParityBox
import TetraStereo.Combinatorics.UniversalMolClarReflections

/-! # Real coordinates for the phase quotient

The anchor coordinate is real. Another coordinate, indexed by
s, will have nonnegative imaginary part. The first convention
fixes phase when the anchor is positive, and the second fixes
conjugation when the imaginary part is positive.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter Comparison
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {D : Type*} {r : D}

abbrev Axes (r : D) := D ⊕ Drop r
abbrev root (r : D) : Axes r := Sum.inl r
abbrev mark (s : Drop r) : Axes r := Sum.inr s

def emit (r : D) : Space (Axes r) →ₗ[ℝ] (D → ℂ) where
  toFun z i := ⟨z (.inl i), if e : i ≠ r then z (.inr ⟨i,e⟩) else 0⟩
  map_add' z w := by
    funext i
    apply Complex.ext
    · rfl
    by_cases p : i = r <;> simp [p]
  map_smul' t z := by
    funext i
    apply Complex.ext
    · simp
    by_cases p : i = r <;> simp [p]

def slice (r : D) (a : D → ℂ) : Space (Axes r) :=
  Sum.elim (fun i => (a i).re) (fun i => (a i.val).im)

theorem slice_cont (r : D) : Continuous (slice r) := by
  refine continuous_pi fun i => ?_
  cases i with
  | inl j => exact Complex.continuous_re.comp (continuous_apply j)
  | inr j => exact Complex.continuous_im.comp (continuous_apply j.val)

theorem emit_re (z : Space (Axes r)) (i : D) : (emit r z i).re = z (.inl i) := rfl

theorem emit_root (z : Space (Axes r)) : emit r z r = (z (root r) : ℂ) := by
  exact Complex.ext rfl (by simp [emit])

theorem emit_mark (z : Space (Axes r)) (s : Drop r) :
    (emit r z s.val).im = z (mark s) := by simp [emit,s.property,mark]

theorem slice_emit (z : Space (Axes r)) : slice r (emit r z) = z := by
  funext i
  cases i with
  | inl j => rfl
  | inr j => exact emit_mark z j

theorem emit_inj (r : D) : Function.Injective (emit r) :=
  Function.LeftInverse.injective slice_emit

theorem emit_slice {a : D → ℂ} (e : (a r).im = 0) : emit r (slice r a) = a := by
  funext i
  apply Complex.ext
  · rfl
  by_cases t : i = r
  · subst i
    rw [emit_root,e,Complex.ofReal_im]
  exact emit_mark (slice r a) ⟨i,t⟩

theorem emit_nonzero {z : Space (Axes r)} (p : z ∈ positive (Axes r)) : emit r z ≠ 0 := by
  intro e
  exact (p (root r)).ne' (congrArg Complex.re (congrFun e r))

variable [Fintype D]

theorem emit_smooth (r : D) : ContDiff ℝ 1 (emit r) :=
  (emit r).toContinuousLinearMap.contDiff

theorem drop_card (r : D) : Fintype.card (Drop r) = Fintype.card D - 1 := by
  simp [Drop]

theorem axes_card (r : D) : Fintype.card (Axes r) = 2 * Fintype.card D - 1 := by
  rw [Fintype.card_sum,drop_card]
  have p := Fintype.card_pos_iff.mpr (show Nonempty D from ⟨r⟩)
  omega

assert_kernel_only emit_slice
end
end TetraStereo.Clar.Parity
