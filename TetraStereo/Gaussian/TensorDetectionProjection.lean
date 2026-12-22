import TetraStereo.Gaussian.TensorDetectionInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graviterra — symmetric idempotents admit affine exposing coordinates

Orthogonal projectors are represented by their real entries in a fixed
orthonormal basis. Idempotence supplies the quadratic expansion of each
entry. Symmetry then makes squared Frobenius distance affine on the
parameter set, including the zero projector and projectors of any rank.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
open Set
universe v

abbrev Projection (I : Type v) [Fintype I] :=
  {p : I → I → ℝ // (∀ i j, p i j = p j i) ∧ (∀ i j, ∑ k, p i k * p k j = p i j)}

namespace Projection
variable {I : Type v} [Fintype I]

def entry (a : I × I) (x : Projection I) := x.val a.1 a.2

def discrepancy (q x : Projection I) :=
  ∑ i, ∑ j, (x.val i j - q.val i j)^2

theorem expansion (I : Type v) [Fintype I] : Expanded (entry (I := I)) := by
  rintro ⟨i,j⟩
  have e : entry (i,j) = ∑ k, entry (i,k) * entry (k,j) := by
    funext x
    rw [Finset.sum_apply]
    exact (x.property.2 i j).symm
  rw [e]
  apply Submodule.sum_mem
  intro k _
  exact Submodule.subset_span ⟨((i,k),(k,j)),rfl⟩

theorem row_square (x : Projection I) (i : I) :
    ∑ j, (x.val i j)^2 = x.val i i := by
  refine Eq.trans (Finset.sum_congr rfl ?_) (x.property.2 i i)
  intro j _
  rw [sq,x.property.1 j i]

theorem bounded (x : Projection I) (i j : I) : |x.val i j| ≤ 1 := by
  have h (k : I) : (x.val i k)^2 ≤ x.val i i :=
    (Finset.single_le_sum (f := fun k => (x.val i k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans_eq (row_square x i)
  have d : x.val i i ≤ 1 := by nlinarith only [h i]
  exact abs_le.mpr ⟨by nlinarith only [h j,d],by nlinarith only [h j,d]⟩

theorem exposes (I : Type v) [Fintype I] : Exposes (discrepancy (I := I)) := by
  constructor
  · exact fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro q x
  constructor
  · intro h
    apply Subtype.ext
    funext i j
    have row : ∑ k, (x.val i k - q.val i k)^2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp h i (Finset.mem_univ _)
    have e : (x.val i j - q.val i j)^2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp row j (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  rintro rfl
  simp [discrepancy]

theorem affine_row (q x : Projection I) (i : I) :
    ∑ j, (x.val i j - q.val i j)^2 =
      x.val i i + q.val i i - 2 * ∑ j, q.val i j * x.val i j := by
  calc
    _ = (∑ j, (x.val i j)^2) + (∑ j, (q.val i j)^2) -
        2 * ∑ j, q.val i j * x.val i j := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [row_square,row_square]

theorem exposed_affine (q : Projection I) : discrepancy q ∈ affine entry := by
  let G := entry (I := I)
  have he (i j : I) : G (i,j) ∈ affine G :=
    Submodule.subset_span (Or.inr (mem_range_self (i,j)))
  have one : (1 : Projection I → ℝ) ∈ affine G := Submodule.subset_span (Or.inl rfl)
  have e : discrepancy q =
      ∑ i, (G (i,i) + q.val i i • (1 : Projection I → ℝ) -
        (2:ℝ) • ∑ j, q.val i j • G (i,j)) := by
    funext x
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [affine_row]
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,Finset.sum_apply,
      smul_eq_mul,mul_one]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun i _ =>
    (affine G).sub_mem ((affine G).add_mem (he i i) ((affine G).smul_mem _ one))
      ((affine G).smul_mem _ (Submodule.sum_mem _ fun j _ => (affine G).smul_mem _ (he i j)))

end Projection
end Graviterra.TensorDetection.Law

#print axioms Graviterra.TensorDetection.Law.Projection.expansion
#print axioms Graviterra.TensorDetection.Law.Projection.bounded
#print axioms Graviterra.TensorDetection.Law.Projection.exposes
#print axioms Graviterra.TensorDetection.Law.Projection.exposed_affine
