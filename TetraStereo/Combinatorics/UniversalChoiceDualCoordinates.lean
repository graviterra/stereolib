import TetraStereo.Combinatorics.UniversalChoiceDualCone
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # Euclidean distance data as sums of one-dimensional measurements

All coordinates use the same labels, measured edges and signed target.
The spatial dimension is unrestricted and may be zero. Coincident
points, loops and duplicate measurements are allowed.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Dual
variable {I M : Type} (edges : M → I × I) (target : I × I) (s : ℝ)

noncomputable def scalar (x : I → ℝ) : (M → ℝ) × ℝ :=
  (fun e => (x (edges e).1 - x (edges e).2)^2,
    s * (x target.1 - x target.2)^2)

noncomputable def spatial {n : ℕ} (x : I → EuclideanSpace ℝ (Fin n)) : (M → ℝ) × ℝ :=
  (fun e => ‖x (edges e).1 - x (edges e).2‖^2,
    s * ‖x target.1 - x target.2‖^2)

theorem scalar_scale (r : ℝ) (x : I → ℝ) :
    scalar edges target s (fun j => r * x j) = (r^2) • scalar edges target s x := by
  apply Prod.ext
  · funext e
    change (r * x (edges e).1 - r * x (edges e).2)^2 = r^2 * (x (edges e).1 - x (edges e).2)^2
    rw [← mul_sub,mul_pow]
  change s * (r * x target.1 - r * x target.2)^2 = r^2 * (s * (x target.1 - x target.2)^2)
  ring

theorem spatial_sum {n : ℕ} (x : I → EuclideanSpace ℝ (Fin n)) :
    spatial edges target s x =
      ((List.ofFn (fun k i => x i k)).map (scalar edges target s)).sum := by
  rw [List.map_ofFn,Fin.sum_ofFn]
  apply Prod.ext
  · funext e
    rw [Prod.fst_sum,Finset.sum_apply]
    simp [spatial,scalar,EuclideanSpace.norm_sq_eq]
  rw [Prod.snd_sum]
  simp [spatial,scalar,EuclideanSpace.norm_sq_eq,Finset.mul_sum]

theorem spatial_mem {n : ℕ} (x : I → EuclideanSpace ℝ (Fin n)) :
    spatial edges target s x ∈ traces (scalar edges target s) :=
  ⟨_,(spatial_sum edges target s x).symm⟩

theorem traces_iff_spatial (p : (M → ℝ) × ℝ) :
    p ∈ traces (scalar edges target s) ↔
      ∃ n : ℕ, ∃ x : I → EuclideanSpace ℝ (Fin n), spatial edges target s x = p := by
  constructor
  · rintro ⟨l,rfl⟩
    refine ⟨l.length,fun i => WithLp.toLp 2 fun k => l.get k i,?_⟩
    rw [spatial_sum]
    change ((List.ofFn l.get).map _).sum = _
    rw [List.ofFn_get]
  rintro ⟨_,x,rfl⟩
  exact spatial_mem edges target s x

assert_kernel_only scalar_scale
assert_kernel_only spatial_sum
assert_kernel_only spatial_mem
assert_kernel_only traces_iff_spatial

end TetraStereo.Combinatorics.Universal.Choice.Dual
