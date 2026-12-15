import TetraStereo.Combinatorics.HexagonAlignment

/-!
# Rational rank-one certificates for signed distance sums

An edge from a to b is the row eₐ − eᵦ. A stress matrix is a signed
sum of outer products of such rows. The quadratic evaluation below
works on arbitrary rows and in any real inner product space.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Stress

open scoped InnerProductSpace

variable {I E J : Type} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def matrix [Fintype E] (w : E → ℚ) (r : E → I → ℚ) (i j : I) : ℚ :=
  ∑ e, w e * r e i * r e j

variable [Fintype I]

noncomputable def read (r : I → ℚ) (p : I → V) := ∑ i, (r i:ℝ) • p i

noncomputable def quadratic (m : I → I → ℚ) (p : I → V) :=
  ∑ i, ∑ j, (m i j:ℝ) * ⟪p i,p j⟫_ℝ

theorem energy [Fintype E] (w : E → ℚ) (r : E → I → ℚ) (p : I → V) :
    (∑ e, (w e:ℝ) * ‖read (r e) p‖^2) = quadratic (matrix w r) p := by
  simp only [← real_inner_self_eq_norm_sq,read,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,Finset.mul_sum,quadratic,matrix]
  push_cast
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [real_inner_comm (p i) (p j)]
  ring

variable [DecidableEq I]

def incidence (edge : I × I) (i : I) : ℚ :=
  (if edge.1 = i then 1 else 0) - (if edge.2 = i then 1 else 0)

@[simp] theorem incidence_read (edge : I × I) (p : I → V) :
    read (incidence edge) p = p edge.1 - p edge.2 := by
  simp [read,incidence,sub_smul,Finset.sum_sub_distrib,apply_ite (fun q : ℚ => (q:ℝ)),ite_smul]

def laplacian [Fintype E] (w : E → ℚ) (edges : E → I × I) :=
  matrix w (fun e => incidence (edges e))

noncomputable def total [Fintype E] (w : E → ℚ) (edges : E → I × I) (p : I → V) :=
  ∑ e, (w e:ℝ) * ‖p (edges e).1 - p (edges e).2‖^2

theorem distance_energy [Fintype E] (w : E → ℚ) (edges : E → I × I) (p : I → V) :
    total w edges p = quadratic (laplacian w edges) p := by
  simpa only [incidence_read,total,laplacian] using energy w (fun e => incidence (edges e)) p

assert_kernel_only energy
assert_kernel_only distance_energy

end TetraStereo.Combinatorics.Universal.Choice.Stress
