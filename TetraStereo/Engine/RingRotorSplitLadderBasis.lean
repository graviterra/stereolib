import TetraStereo.Engine.RingRotorSplitSpectral
import Mathlib.Analysis.Matrix.PosDef

/-! # Orthogonal expansion of a positive matrix resolvent -/
set_option autoImplicit false
noncomputable section
open Real Matrix
open scoped RealInnerProductSpace
namespace TetraStereo.Engine.RingSaddle.Spectral.Ladder
variable {n : ℕ}

def value (q u : Fin n → ℝ) (x : ℝ) := ∑ i, (u i)^2 / (q i+x)

theorem parseval (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (v w : Fin n → ℝ) :
    ∑ i, (b i ⬝ᵥ v) * (b i ⬝ᵥ w) = v ⬝ᵥ w := by
  have he := b.sum_inner_mul_inner (WithLp.toLp 2 v) (WithLp.toLp 2 w)
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at he
  rw [dotProduct_comm v w,← he]
  exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm w]

theorem resolvent {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {v w : Fin n → ℝ} {e : ℝ} (he : 0 < e) (hw : A *ᵥ w + e • w = v) :
    value hA.1.eigenvalues (fun i => hA.1.eigenvectorBasis i ⬝ᵥ v) e = v ⬝ᵥ w := by
  have hs : Aᵀ = A := by simpa using hA.1.eq
  rw [← parseval hA.1.eigenvectorBasis]
  apply Finset.sum_congr rfl
  intro i _
  let u := ⇑(hA.1.eigenvectorBasis i)
  have hu : u ⬝ᵥ v = (hA.1.eigenvalues i+e)*(u ⬝ᵥ w) := by
    rw [← hw,dotProduct_add,dotProduct_mulVec,← mulVec_transpose,hs]
    change ((A *ᵥ ⇑(hA.1.eigenvectorBasis i)) ⬝ᵥ w) + _ = _
    rw [hA.1.mulVec_eigenvectorBasis,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,add_mul]
  change (u ⬝ᵥ v)^2 / _ = (u ⬝ᵥ v)*(u ⬝ᵥ w)
  rw [hu,div_eq_iff (add_pos (hA.eigenvalues_pos i) he).ne']
  ring

assert_kernel_only resolvent
end TetraStereo.Engine.RingSaddle.Spectral.Ladder
