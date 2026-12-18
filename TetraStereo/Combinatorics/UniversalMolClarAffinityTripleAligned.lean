import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleTotal

/-! # Deferring the remaining spin yields an exact real measurement -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

namespace Prefix

variable (p : Prefix) (r : Bool)

def L (v : Spin) := p.left (p.finish r) * pair p.x v
def R (v : Spin) := p.right (p.finish r) * pair p.g v

/-- A fourth, entirely real axis chosen after seeing the third batch. -/
theorem align_exists : ∃ q, Ortho q ∧ ∀ t,
    (p.L r (q t))^2 + (p.R r (q t))^2 = 8 * p.L r (q t) * p.R r (q t) := by
  let f (v) := (p.L r v)^2 + (p.R r v)^2 - 8*p.L r v*p.R r v
  let U := p.left (p.finish r)
  let W := p.right (p.finish r)
  let A := U^2*p.x.1^2 + W^2*p.g.1^2 - 8*U*W*p.x.1*p.g.1
  let B := 2*(U^2*p.x.1*p.x.2 + W^2*p.g.1*p.g.2) -
    8*U*W*(p.x.1*p.g.2+p.x.2*p.g.1)
  let C := U^2*p.x.2^2 + W^2*p.g.2^2 - 8*U*W*p.x.2*p.g.2
  have e (v) : f v = quad A B C v := by
    simp only [f,A,B,C,quad,L,R,U,W,pair]
    ring
  have s : A+C = 0 := by
    calc
      _ = U^2*pair p.x p.x + W^2*pair p.g p.g - 8 * pair p.x p.g * U * W := by
        simp only [A,C,pair]; ring
      _ = _ := by rw [p.xx,p.gg,mul_one,mul_one]; exact sub_eq_zero.mpr (p.equilibrium r)
  obtain ⟨q,h,b⟩ := balanced_axis A B C e s
  exact ⟨q,h,fun t => sub_eq_zero.mp (b t)⟩

def align := (p.align_exists r).choose

theorem align_ortho : Ortho (p.align r) := (p.align_exists r).choose_spec.1

theorem align_balance (t) : (p.L r (p.align r t))^2 + (p.R r (p.align r t))^2 =
    8 * p.L r (p.align r t) * p.R r (p.align r t) := (p.align_exists r).choose_spec.2 t

theorem align_sum :
    (∑ t, ((p.L r (p.align r t))^2 + (p.R r (p.align r t))^2)) =
      p.sqsum (p.finish r) := by
  simp only [L,R,mul_pow,sum_add_distrib,←mul_sum,(p.align_ortho r).sum_sq,
    p.xx,p.gg,mul_one,sqsum]

end Prefix

assert_kernel_only Prefix.align_ortho
assert_kernel_only Prefix.align_balance
assert_kernel_only Prefix.align_sum

end
end TetraStereo.Clar.Affinity.Triple
