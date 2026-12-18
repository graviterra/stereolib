import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanLabel

/-! # Real samples on the sup-norm sphere
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

open Metric
variable {J : Type*} {N : ℕ} {S : Finset J} {p x y : Node J} {δ : ℝ}

def below (J : Type*) : Space J := fun _ => -1
def above (J : Type*) : Space J := fun _ => 1
def readGrid (N : ℕ) (x : Node J) := sample (below J) (above J) (2*N) x

theorem box_order (J : Type*) : below J ≤ above J := fun _ => by simp [below,above]

def Mesh (N : ℕ) (δ : ℝ) := width (below Unit) (above Unit) (2*N) () < δ

theorem mesh_exists (d : 0 < δ) : ∃ N : ℕ, 0 < N ∧ Mesh N δ := by
  obtain ⟨N,m,t⟩ := fine (below Unit) (above Unit) d
  exact ⟨N,by omega,t ()⟩

variable [Fintype J]

theorem read_neg (m : 0 < N) (t : ∀ i, x i ≤ 2*N) :
    readGrid N (rev univ (2*N) x) = -readGrid N x := by
  unfold readGrid
  rw [reflect_sample _ _ _ (by omega) t]
  funext i
  simp [Parity.reflect,below,above]

theorem read_sphere (m : 0 < N) (r : Outer N S p) (v : Vertex S p x) :
    readGrid N x ∈ sphere (0 : Space J) 1 := by
  have n : 0 < 2*N := by omega
  have h := sample_mem (box_order J) n (r.1.vertex v)
  rw [mem_sphere_zero_iff_norm]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨h.1 i,h.2 i⟩
  obtain ⟨i,e,b⟩ := r.2
  have t : x i = p i := (v i).resolve_right (fun z => e z.1)
  refine le_trans ?_ (norm_le_pi_norm _ i)
  change 1 ≤ ‖atGrid (below J) (above J) (2*N) i (x i)‖
  rcases b with b|b
  · simp [t,b,below]
  rw [t,b,at_end _ _ n]
  simp [above]

theorem read_close (d : 0 < δ) (t : Mesh N δ) (v : Vertex S p x) (u : Vertex S p y) :
    dist (readGrid N x) (readGrid N y) < δ :=
  (v.tile (box_order J)).close (u.tile (box_order J)) d fun _ => t

assert_kernel_only read_sphere
assert_kernel_only read_close
end
end TetraStereo.Clar.Six.Fan
