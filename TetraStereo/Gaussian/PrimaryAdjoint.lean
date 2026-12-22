import TetraStereo.Gaussian.PrimaryKernels

/-!
# Graviterra — the primary law under adjunction

The adjoint is needed only as a relation on the available old and new
operators. It reverses products, preserves sums, fixes the coefficient
field and exchanges the image of one operator with the annihilator of
the kernel of its partner. Rank equality follows for every polynomial,
as does equality of all primary weights. A local application should pair
each event with its dual event. Individual events need not be fixed.
-/

noncomputable section
namespace Graviterra.Primary
open Polynomial LinearMap
variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {T : Module.End K V} {U : Module.End K W}
  {R : Ranked T} {S : Ranked U}

structure Adjoint (R : Ranked T) (S : Ranked U) where
  pairs : Module.End K V → Module.End K W → Prop
  named : pairs T U
  scalar : ∀ c : K, pairs (algebraMap K (Module.End K V) c) (algebraMap K (Module.End K W) c)
  add : ∀ {a b c d}, pairs a b → pairs c d → pairs (a+c) (b+d)
  mul : ∀ {a b c d}, pairs a b → pairs c d → pairs (a*c) (d*b)
  codim : ∀ {a b}, pairs a b → R.r (LinearMap.range a) + S.r (ker b) = 1

namespace Adjoint
variable (D : Adjoint R S)

theorem power (n : ℕ) : D.pairs (T^n) (U^n) := by
  induction n with
  | zero => simpa using D.scalar 1
  | succ n ih => rw [pow_succ,pow_succ' U]; exact D.mul ih D.named

theorem polynomial (p : K[X]) : D.pairs (aeval T p) (aeval U p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add]
    exact D.add hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,
      aeval_X,aeval_X,aeval_C,aeval_C,Algebra.commutes a (U^n)]
    exact D.mul (D.scalar a) (D.power n)

include D

theorem kernel (p : K[X]) : R.r (ker (aeval T p)) = S.r (ker (aeval U p)) := by
  have ok : R.ok ⊤ := by simpa using R.kernel 0
  have h := R.nullity p ok
  rw [R.top,top_inf_eq,Submodule.map_top] at h
  linarith only [h,D.codim (D.polynomial p)]

theorem growth (p : K[X]) (n : ℕ) :
    (R.profile p).w n = (S.profile p).w n := by
  simpa only [Ranked.profile,level,map_pow] using D.kernel (p^n)

theorem weight (p : K[X]) (n : ℕ) :
    (R.profile p).weight n = (S.profile p).weight n := by
  simp only [Profile.weight,Profile.step,D.growth]

theorem support (hr : R.Strict) (hs : S.Strict) (p : K[X]) (n : ℕ) :
    lower (aeval T p) n < level (aeval T p) (n+1) ↔
    lower (aeval U p) n < level (aeval U p) (n+1) := by
  rw [← R.support_iff hr,← S.support_iff hs,D.weight]

theorem law (f : ι → K[X]) (pair : Pairwise fun i j => IsCoprime (f i) (f j)) :
    R.law f pair = S.law f pair :=
  Law.ext_w (fun i n => D.growth (f i) n)

end Adjoint
end Graviterra.Primary

#print axioms Graviterra.Primary.Adjoint.polynomial
#print axioms Graviterra.Primary.Adjoint.kernel
#print axioms Graviterra.Primary.Adjoint.weight
#print axioms Graviterra.Primary.Adjoint.support
#print axioms Graviterra.Primary.Adjoint.law
