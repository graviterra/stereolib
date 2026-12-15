import TetraStereo.KernelOnly
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-!
# A positive Gram pivot removes one ambient dimension

Subtract the projection onto the pivot, then express all the remaining
vectors in a single orthonormal basis of its orthogonal complement.
Conversely, one extra coordinate restores the projected products.
The argument applies in every dimension, including a zero-dimensional
residual space, and does not require distinct list entries.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas

open Submodule
open scoped InnerProductSpace

variable {I : Type*}

noncomputable def residual (G : I → I → ℝ) (a i j : I) :=
  G i j - G i a * G a j / G a a

def FitsGram (G : I → I → ℝ) (k : ℕ) (xs : List I) : Prop :=
  ∃ p : I → EuclideanSpace ℝ (Fin k), ∀ i ∈ xs, ∀ j ∈ xs, ⟪p i,p j⟫_ℝ = G i j

variable {G : I → I → ℝ} {a : I} {xs : List I} {k : ℕ}

theorem step_down (h : FitsGram G (k+1) (a::xs)) (pos : 0 < G a a) :
    FitsGram (residual G a) k xs := by
  obtain ⟨p,hp⟩ := h
  have ha : a ∈ a::xs := List.mem_cons_self
  have aa := hp a ha a ha
  have nz : p a ≠ 0 := by
    intro eq
    rw [eq,inner_zero_left] at aa
    exact pos.ne aa
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k+1))) = k+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let c (i : I) := ⟪p a,p i⟫_ℝ / G a a
  have orth (i : I) : ⟪p a,p i - c i • p a⟫_ℝ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,aa]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ pos.ne').symm
  let u (i : I) : (ℝ ∙ p a)ᗮ :=
    ⟨p i - c i • p a,mem_orthogonal_singleton_iff_inner_right.mpr (orth i)⟩
  let B := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) k nz
  refine ⟨fun i => B.repr (u i),?_⟩
  intro i hi j hj
  have left := List.mem_cons_of_mem a hi
  have right := List.mem_cons_of_mem a hj
  rw [B.repr.inner_map_map]
  change ⟪p i - c i • p a,p j - c j • p a⟫_ℝ = _
  rw [inner_sub_left,real_inner_smul_left,orth,mul_zero,sub_zero,inner_sub_right,
    real_inner_smul_right,hp i left j right,hp i left a ha]
  unfold c residual
  rw [hp a ha j right]
  ring

private noncomputable def prepend (u : ℝ) (p : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin (k+1)) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ : Fin (k+1) => ℝ) u (fun i => p i))

private theorem prepend_inner (u v : ℝ) (p q : EuclideanSpace ℝ (Fin k)) :
    ⟪prepend u p,prepend v q⟫_ℝ = u*v + ⟪p,q⟫_ℝ := by
  simp [prepend,PiLp.inner_apply,Fin.sum_univ_succ,mul_comm]

theorem step_up (sym : ∀ i j, G i j = G j i) (pos : 0 < G a a)
    (h : FitsGram (residual G a) k xs) : FitsGram G (k+1) xs := by
  obtain ⟨p,hp⟩ := h
  refine ⟨fun i => prepend (G i a / Real.sqrt (G a a)) (p i),?_⟩
  intro i hi j hj
  rw [prepend_inner,hp i hi j hj,residual,div_mul_div_comm,← sq,Real.sq_sqrt pos.le,sym j a]
  ring

assert_kernel_only step_down
assert_kernel_only step_up

end TetraStereo.Combinatorics.UniversalStereo.Atlas
