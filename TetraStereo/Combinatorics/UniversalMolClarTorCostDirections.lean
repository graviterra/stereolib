import TetraStereo.Combinatorics.UniversalMolClarTorCostDiagonal

/-! # Two-by-two linear algebra for local test spans

The diagonal and the symmetric and antisymmetric cross entries
can be separated by complex linear combinations of observable
matrices. The input data are still ordinary Pauli expectations.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

variable {P : Obs Bool → Prop} {M : Obs Bool}

def diagPart (M : Obs Bool) : Obs Bool := fun s t => if s = t then M s t else 0

theorem span_cancel {c : ℂ} (n : c ≠ 0) (h : Span P (scaled c M)) : Span P M := by
  have e : scaled c⁻¹ (scaled c M) = M := by
    funext s t
    rw [scaled,scaled,← mul_assoc,inv_mul_cancel₀ n,one_mul]
  exact e ▸ h.smul c⁻¹

theorem span_z (u : Span P eye) (v : Span P M) (d : Diagonal M)
    (n : M false false ≠ M true true) : Span P (pauli Z) := by
  apply span_cancel (sub_ne_zero.mpr n)
  have e : scaled (M false false - M true true) (pauli Z) =
      scaled 2 M + scaled (-(M false false + M true true)) eye := by
    funext s t
    cases s <;> cases t <;>
      simp [scaled,pauli,entry,sign,eye,d false true (by decide),d true false (by decide)] <;> ring
  rw [e]
  exact .add (v.smul _) (u.smul _)

theorem span_diag (u : Span P eye) (v : Span P (pauli Z)) (M : Obs Bool) :
    Span P (diagPart M) := by
  have e : diagPart M = scaled ((M false false + M true true)/2) eye +
      scaled ((M false false - M true true)/2) (pauli Z) := by
    funext s t
    cases s <;> cases t <;> simp [diagPart,scaled,pauli,entry,sign,eye] <;> ring
  rw [e]
  exact .add (u.smul _) (v.smul _)

theorem span_x (u : Span P eye) (v : Span P (pauli Z)) (m : Span P M)
    (h : M false true = M true false) (n : M false true + M true false ≠ 0) :
    Span P (pauli X) := by
  apply span_cancel n
  have e : scaled (M false true + M true false) (pauli X) =
      scaled 2 M + scaled (-2) (diagPart M) := by
    funext s t
    cases s <;> cases t <;> simp [diagPart,scaled,pauli,entry,h] <;> ring
  rw [e]
  exact .add (m.smul _) ((span_diag u v M).smul _)

theorem span_y (u : Span P eye) (v : Span P (pauli Z)) (m : Span P M)
    (h : M false true + M true false = 0) (n : M false true - M true false ≠ 0) :
    Span P (pauli Y) := by
  apply span_cancel n
  have b : M false true = -M true false := eq_neg_of_add_eq_zero_left h
  have e : scaled (M false true - M true false) (pauli Y) =
      scaled (-2 * Complex.I) M + scaled (2 * Complex.I) (diagPart M) := by
    funext s t
    cases s <;> cases t <;> simp [diagPart,scaled,pauli,entry,sign,b] <;> ring
  rw [e]
  exact .add (m.smul _) ((span_diag u v M).smul _)

theorem span_full (u : Span P eye) (v : Span P (pauli Z))
    (x : M false true + M true false ≠ 0 → Span P (pauli X))
    (y : M false true - M true false ≠ 0 → Span P (pauli Y)) : Span P M := by
  have e : M = diagPart M + scaled ((M false true + M true false)/2) (pauli X) +
      scaled ((M false true - M true false)*Complex.I/2) (pauli Y) := by
    funext s t
    cases s <;> cases t <;> simp [diagPart,scaled,pauli,entry,sign] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [e]
  apply Span.add
  · apply Span.add (span_diag u v M)
    by_cases n : M false true + M true false = 0
    · rw [n,zero_div]
      have z : scaled 0 (pauli X) = 0 := by funext i j;simp [scaled]
      rw [z]
      exact .zero
    exact (x n).smul _
  by_cases n : M false true - M true false = 0
  · rw [n,zero_mul,zero_div]
    have z : scaled 0 (pauli Y) = 0 := by funext i j;simp [scaled]
    rw [z]
    exact .zero
  exact (y n).smul _

assert_kernel_only span_z
assert_kernel_only span_x
assert_kernel_only span_y
assert_kernel_only span_full
end
end TetraStereo.Clar.TorCost
