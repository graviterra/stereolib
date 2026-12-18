import TetraStereo.Combinatorics.UniversalMolClarTorusSampling

/-! # Injective row sampling implies an extreme point

A positive summand of X Xᴴ cannot have any range outside the span
of the columns of X. Left-inverting the factor then turns agreement
of all prescribed diagonals into equality of the summand itself.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density density_mul amplitude positive_factor)
open scoped Matrix ComplexOrder
variable {h r : ℕ} {w : Label h → ℂ} {X : Rows h r}

theorem summand_range {A B D : Coord h}
    (a : A.PosSemidef) (b : B.PosSemidef)
    {u v : ℝ} (p : 0 < u) (q : 0 < v)
    (e : u • A + v • B = X * Xᴴ) (z : D * X = 0) : D * A = 0 := by
  have m : D * (u • A) * Dᴴ + D * (v • B) * Dᴴ = 0 := by
    rw [← Matrix.add_mul,← Matrix.mul_add,e,← Matrix.mul_assoc,z,Matrix.zero_mul,
      Matrix.zero_mul]
  have t := congrArg Matrix.trace m
  rw [Matrix.trace_add,Matrix.trace_zero] at t
  have j := ((add_eq_zero_iff_of_nonneg
    ((a.smul p.le).mul_mul_conjTranspose_same D).trace_nonneg
    ((b.smul q.le).mul_mul_conjTranspose_same D).trace_nonneg).mp t).1
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul] at j
  have y := (smul_eq_zero.mp j).resolve_left p.ne'
  obtain ⟨F,hat⟩ := positive_factor a
  rw [hat,density_mul,← Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.conjTranspose_mul] at y
  rw [hat,density_mul,← Matrix.mul_assoc,Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp y,
    Matrix.zero_mul]

theorem represented {A B : Coord h} (a : A.PosSemidef) (b : B.PosSemidef)
    {u v : ℝ} (p : 0 < u) (q : 0 < v) (e : u • A + v • B = X * Xᴴ)
    (rank : X.rank = r) : ∃ M : Square r, A = X * M * Xᴴ := by
  obtain ⟨Y,m⟩ := left_inverse rank
  have z : (1-X*Y) * X = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,m,Matrix.mul_one,sub_self]
  have eq := summand_range a b p q e z
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at eq
  have eq' := congrArg Matrix.conjTranspose eq
  rw [Matrix.conjTranspose_mul,a.isHermitian.eq] at eq'
  refine ⟨Y * A * Yᴴ,?_⟩
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← eq,Matrix.mul_assoc,← Matrix.conjTranspose_mul]
  exact eq'

theorem extreme_of_sample (m : X * Xᴴ ∈ body w) (rank : X.rank = r)
    (inj : Function.Injective (sample X)) : X * Xᴴ ∈ (body w).extremePoints ℝ := by
  refine ⟨m,?_⟩
  rintro A a B b ⟨u,v,p,q,_,e⟩
  obtain ⟨M,rfl⟩ := represented a.1 b.1 p q e rank
  have y : M = 1 := by
    apply inj
    funext s
    rw [sample_apply,sample_apply,Matrix.mul_one,a.2,m.2]
  rw [y,Matrix.mul_one]

assert_kernel_only summand_range
assert_kernel_only represented
assert_kernel_only extreme_of_sample
end
end TetraStereo.Clar.Torus
