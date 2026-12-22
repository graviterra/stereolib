import TetraStereo.Gaussian.PrimaryResidualField
import TetraStereo.Gaussian.PrimaryOrbitGeometry
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Graviterra — assembling the residual list hypotheses

A family containing all monic irreducibles is cofinal for divisibility.
On the common polynomial image, the restricted field is then constructed
from global strict rank and literal meets. For every positive-mass
application of the residual formula, actual old tuple geometry supplies
the list argument. The global rank Q and the ranks R in a local comparison
need not be the same.
-/

noncomputable section
namespace Graviterra.Primary
open Polynomial LinearMap Chain Companion
variable {K V W ι : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {T : Module.End K V} {f : ι → K[X]}
  {A J : V →ₗ[K] W} {Z : Submodule K V}

theorem Ranked.complete_cofinal
    (complete : ∀ p : K[X], p.Monic → Irreducible p → ∃ i, f i = p) :
    Ranked.Cofinal f := by
  classical
  intro p
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun h => (h rfl).elim
  | unit p u =>
    intro _
    exact ⟨(∅,0),u.dvd⟩
  | mul p q np irr ih =>
    intro _
    obtain ⟨⟨s,n⟩,d⟩ := ih np
    obtain ⟨i,hi⟩ := complete _ (monic_normalize irr.ne_zero)
      ((associated_normalize q).irreducible_iff.mp irr)
    have a : q ∣ f i := hi.symm ▸ (dvd_normalize_iff.mpr dvd_rfl)
    have b : q ∣ ∏ j ∈ insert i s, f j :=
      a.trans (Finset.dvd_prod_of_mem f (Finset.mem_insert_self _ _))
    have c : p ∣ ∏ j ∈ insert i s, f j ^ n :=
      d.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_insert i s))
    refine ⟨(insert i s,n+1),?_⟩
    change q*p ∣ ∏ j ∈ insert i s, f j ^ (n+1)
    simp only [pow_succ',Finset.prod_mul_distrib]
    exact mul_dvd_mul b c

structure ResidualCarrier (Q : Ranked T) (f : ι → K[X]) where
  strict : Q.Strict
  literal : Q.Infima ι
  meet : ∀ {L M}, Q.ok L → Q.ok M → Q.ok (L ⊓ M)
  complete : ∀ p : K[X], p.Monic → Irreducible p → ∃ i, f i = p

namespace ResidualCarrier
attribute [local instance] OrbitGeometry.lattice
variable {Q : Ranked T} (C : ResidualCarrier Q f)

def field (live : freePart T f ≠ ⊥) : OrbitField T (freePart T f) (RationalField K) :=
  Q.rational C.strict C.literal C.meet f (Ranked.complete_cofinal C.complete) live

structure Geometry (R : Ranks A J) (Z : Submodule K V) where
  fibres : ∀ live n, OrbitGeometry R (C.field live) n
  contains : ∀ live n, ∃ x, (fibres live n).I.old x = chainSpace A J Z n

variable {R : Ranks A J} {γ : ℝ}

theorem live (zero : R.r ⊥ = 0) (pos : 0 < R.r ⊤)
    (restrict : R.r (⊤ ⊓ freePart T f) = γ * R.r ⊤) (h : γ ≠ 0) :
    freePart T f ≠ ⊥ := by
  intro e
  rw [e,inf_bot_eq,zero] at restrict
  exact mul_ne_zero h pos.ne' restrict.symm

/-- This type is exactly the last field of Residual. Both numerical
identities come from maps on actual chain spaces. -/
def evidence (geo : C.Geometry R Z) (zero : R.r ⊥ = 0) (pos : 0 < R.r ⊤)
    (restrict : R.r (⊤ ⊓ freePart T f) = γ * R.r ⊤) (h : γ ≠ 0) (n : ℕ) :
    LocalList K n (R.inputs n (chainSpace A J Z n ⊓ box (freePart T f) n))
      (R.r ((chainSpace A J Z n).comap (orbit T n) ⊓ freePart T f)) :=
  let nz := live zero pos restrict h
  (OrbitGeometry.lists (geo.fibres nz) (geo.contains nz) n).localize

end ResidualCarrier
end Graviterra.Primary

#print axioms Graviterra.Primary.Ranked.complete_cofinal
#print axioms Graviterra.Primary.ResidualCarrier.field
#print axioms Graviterra.Primary.ResidualCarrier.evidence
