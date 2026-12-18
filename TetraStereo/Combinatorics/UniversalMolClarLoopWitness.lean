import TetraStereo.Combinatorics.UniversalMolClarLoopTransitions

/-! # Exact three- and four-spin interference signals

Both moments are unconditional. Their small scale comes from the
two spanning-loop configurations per transition and the norm of
the fifty-spin vector. No spectator outcomes are required.
-/
namespace TetraStereo.Clar.Circle
open Finset Quantum Inertia Letter Bonds
open scoped Classical ComplexConjugate
noncomputable section

theorem form_reverse {J : Type*} [Fintype J] [DecidableEq J]
    (w : Quantum.Word J) (a b : Spin J → ℂ) :
    form b a (matrix w) = conj (form a b (matrix w)) := by
  simp only [form,map_sum,map_mul,Quantum.hermitian]
  simp only [starRingEnd_apply,star_star]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem diagonal_block (b : Bool) (p r : Row) (e : p 9 = r 9) :
    form (atom p) (atom r) (matrix (test b)) = 0 := by
  rw [form_pauli]
  simp only [atom_real,changes,exclude p r e,zero_mul,sum_const_zero]

def residual (x : State) := atom Q x - atom R x

private theorem exclude_difference (p r : Row) (e : p 9 = r 9) (x : State) :
    conj (atom p x - atom r x) * (atom p (changed x) - atom r (changed x)) = 0 := by
  rw [map_sub,atom_real,atom_real,mul_sub,sub_mul,sub_mul,exclude p p rfl,
    exclude p r e,exclude r r rfl,exclude r p e.symm]
  ring

theorem residual_zero (b : Bool) :
    form residual residual (matrix (test b)) = 0 := by
  rw [form_pauli]
  exact sum_eq_zero fun x _ => mul_eq_zero_of_left (by
    rw [changes]
    exact exclude_difference Q R (by decide +kernel) x) _

theorem cross (b : Bool) :
    form (atom P) residual (matrix (test b)) = 4 * (if b then -1 else Complex.I) := by
  have eq (O : Obs State) : form (atom P) residual O =
      form (atom P) (atom Q) O - form (atom P) (atom R) O := by
    simp only [form,residual,mul_sub,sub_mul,sum_sub_distrib]
  have q := transition b true
  have r := transition b false
  simp only [next,if_true,Bool.false_eq_true,if_false] at q r
  rw [eq,q,r]
  ring

theorem superpose {H : Type*} [Fintype H] (a c : H → ℂ) (u : ℂ) (O : Obs H) :
    form (fun x => a x + u*c x) (fun x => a x + u*c x) O =
    form a a O + u * form a c O + conj u * form c a O + conj u * u * form c c O := by
  simp only [form,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [map_add,map_mul]
    ring

theorem unnormalized (u : ℂ) (b : Bool) :
    form (raw u) (raw u) (matrix (test b)) = -8 * (if b then (u.re:ℂ) else (u.im:ℂ)) := by
  have eq : raw u = fun x => atom P x + u * residual x := rfl
  rw [eq,superpose,diagonal_block _ P P rfl,residual_zero,
    form_reverse (test b) (atom P) residual,cross]
  cases b <;> apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem reduction (u : ℂ) (b : Bool) :
    moment u (test b) = (denominator:ℂ)⁻¹ * form (raw u) (raw u) (matrix (test b)) := by
  have n : conj scalar * scalar = (denominator:ℂ)⁻¹ := by
    rw [← Complex.normSq_eq_conj_mul_self,scalar_norm,Complex.ofReal_inv]
  rw [moment,ensemble,read_vector,form_pauli,form_pauli,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [psi_eq,psi_eq,changes,keeps_sign,map_mul,map_mul]
  calc
    _ = (conj scalar * scalar) * (conj (signed x) * signed x) *
          (conj (raw u x) * raw u (changed x) * coeff (test b) x) := by ring
    _ = _ := by rw [n,sign_unit,mul_one]

/-- X on R9, Y on R13 and Z on R10. -/
theorem xyz (u : ℂ) : moment u (test false) = -(u.im:ℂ) / (23 * 2^19) := by
  rw [reduction,unnormalized]
  norm_num [denominator]
  ring

/-- X on R9 and R13 and Z on R10 and R14. -/
theorem xxzz (u : ℂ) : moment u (test true) = -(u.re:ℂ) / (23 * 2^19) := by
  rw [reduction,unnormalized]
  norm_num [denominator]
  ring

assert_kernel_only cross
assert_kernel_only xyz
assert_kernel_only xxzz
end
end TetraStereo.Clar.Circle
