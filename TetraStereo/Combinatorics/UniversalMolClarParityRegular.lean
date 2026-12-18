import TetraStereo.Combinatorics.UniversalMolClarParityShear
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # An isolated regular fiber is impossible in a folded box

Compose with the inverse derivative and straighten the ray by a
small shear. Its initial direction can therefore vary over an
open cone, useful for avoiding boundary images of codimension two.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter
open scoped Classical Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {a b y : Space ι} {h j : ι} {F : Space ι → Space ι}
  {R : Finset ι} {A : Space ι ≃L[ℝ] Space ι} {s : Space ι}

theorem linear_error (D : HasFDerivAt F A.toContinuousLinearMap y) :
    ∀ᶠ z in 𝓝 y, ‖A.symm (F z - F y) - (z - y)‖ ≤ (1/4) * ‖z - y‖ := by
  have M := A.symm.toContinuousLinearMap.hasFDerivAt.comp y (D.sub_const (F y))
  have E := HasFDerivAtFilter.isLittleO M
  filter_upwards [E.bound (by norm_num : 0 < (1/4:ℝ))] with z p
  simpa using p

theorem no_regular (D : HasFDerivAt F A.toContinuousLinearMap y)
    (inside : Between a b y) (c : Continuous F)
    (single : ∀ z ∈ Set.Icc a b, F z = F y → z = y)
    (t : h ∉ R) (rich : R.Nonempty) (fold : Fold a b h R F)
    (near : ‖s - axis j‖ < 1 / 8)
    (away : ∀ z ∈ Set.Icc a b, ∀ r : ℝ, 0 ≤ r → F y - F z = r • A s → Safe a b h z) :
    False := by
  let X (z) := A.symm (F z - F y)
  let G (z) := shear j s (X z)
  have p : 0 < s j := lt_trans (by norm_num) (near_pos near)
  have cg : Continuous G :=
    (shear_cont j s).comp (A.symm.continuous.comp (c.sub continuous_const))
  refine deform (F := G) (j := j) inside cg ?_ t rich ?_ ?_ ?_
  · intro z m e
    apply single _ m
    exact sub_eq_zero.mp (A.symm.injective ((shear_zero p e).trans (map_zero A.symm).symm))
  · intro z m e
    unfold G X
    rw [fold _ m e]
  · intro z m ray
    obtain ⟨q,k⟩ := shear_ray p ray
    apply away _ m _ (neg_nonneg.mpr q)
    have v := congrArg A k
    unfold X at v
    rw [A.apply_symm_apply,map_smul] at v
    rw [neg_smul,←v,neg_sub]
  · filter_upwards [linear_error D] with z e
    intro u
    rw [dist_eq_norm]
    exact shear_close near e (norm_pos_iff.mpr (sub_ne_zero.mpr u))

assert_kernel_only no_regular
end
end TetraStereo.Clar.Parity
