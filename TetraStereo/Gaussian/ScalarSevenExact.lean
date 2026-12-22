import TetraStereo.Gaussian.ScalarGaussianTests
import TetraStereo.Gaussian.ScalarIntrinsic

/-!
# Graviterra — exact completed exchange for the seven-reading model

One countable family of tests characterizes the ordinary scalars admitting
the joint rank symmetry. Every successful parameter gives the original
solution, now on the entire closed diagram with both graphs adjoined.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Set Hat Shear ScalarTerms ScalarTable ScalarJoint

theorem motion_interchange {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
    {X Y : Space S →+ Space S} {J : Space S ≃ₗ[ℚ] Space S}
    (h : Motion D (pairOp X Y) J) : Interchange D X Y J := by
  refine ⟨h.twice,h.exchange false,h.exchange true,?_⟩
  intro I _ P hp v
  have e : (fun u => J ∘ u) '' P = P := h.fixed hp
  constructor
  · exact fun hv => e.subset ⟨_,hv,rfl⟩
  intro hm
  obtain ⟨u,hu,he⟩ := e.symm.subset hm
  have eq : u = v := funext fun i => J.injective (congrFun he i)
  exact eq ▸ hu

variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {c : Dyadic.Field2} {J : V I u hu ≃ₗ[ℚ] V I u hu}

theorem motion_witness
    (h : Motion (observed I u hu) (pairOp (shear I u hu) (action I u hu c)) J) :
    Witness u hu (codes I) c J := by
  have t := motion_interchange h
  exact ⟨t,fun e => t.commutes (has_frame u hu (codes I) e),
    obstruction I u hu c J.toEquiv t.forward⟩

namespace Seven
section
variable [Module ℚ (W u hu)] {g : W u hu ≃ₗ[ℚ] W u hu}

abbrev Symmetry (c : Dyadic.Field2) (g : W u hu ≃ₗ[ℚ] W u hu) :=
  Motion (observed Γ u hu) (pairOp (U u hu) (M u hu c)) g

theorem solution (h : Symmetry u hu c g) : Solution u hu c g := by
  have hj := motion_witness u hu h
  refine ⟨hj.twice,hj.forward,hj.backward,Witness.left_commute u hu hj,?_,?_,
    reversal u hu hj,hj.moved,no_partner_graph u hu hj⟩
  · exact fun B p K _ => hj.setwise (contains_reports u hu B p K)
  exact fun {_} [_] {_} hp => old_fixed u hu hj hp

theorem exchange_iff (c : Dyadic.Field2) :
    (∀ t, passes Γ u hu c t) ↔ ∃ j, Solution u hu c j ∧ Symmetry u hu c j := by
  rw [← test_iff,good_iff]
  exact ⟨fun ⟨g,hg⟩ => ⟨g,solution u hu hg,hg⟩,fun ⟨g,_,hg⟩ => ⟨g,hg⟩⟩

theorem isometry {K : Type} [Fintype K] {P Q : Set (K → W u hu)}
    (h : Symmetry u hu c g)
    (hp : Full (ambient (model Γ u hu)) (observed Γ u hu) (pairOp (U u hu) (M u hu c)) P)
    (hq : Full (ambient (model Γ u hu)) (observed Γ u hu) (pairOp (U u hu) (M u hu c)) Q) :
    gap (renamed g P) (renamed g Q) = gap P Q := by
  have hr : SameRanks (ranked (model Γ u hu)) (observed Γ u hu)
      (pairOp (U u hu) (M u hu c)) := (same_iff_motion (experiment Γ u hu).old
    (contains_observed Γ u hu).linear
    (has_graph _ (stageShear Γ u hu)) (Dyadic.arithmetic (dyadic Γ u hu) c)).mpr ⟨g,h⟩
  apply Motion.isometry _ h hp hq
  refine ⟨(experiment Γ u hu).old,?_,hr⟩
  rintro (_|_)
  · exact has_graph _ (stageShear Γ u hu)
  exact Dyadic.arithmetic (dyadic Γ u hu) c

end

theorem exact_exchange :
    letI := scalars Γ u hu
    Fintype.card Γ = 168 ∧ Countable (Test Γ u hu) ∧
    {c | ∃ t, ¬ passes Γ u hu c t}.Countable ∧
    ∀ c, Gap (ranked (model Γ u hu)) (M u hu c) (U u hu) ∧
      ((∀ t, passes Γ u hu c t) ↔ ∃ j, Solution u hu c j ∧ Symmetry u hu c j) ∧
      ∀ z, CubicFunction.Nonconstant z →
        ((∀ t, passes Γ u hu c t) ↔ ∃ j, Motion (observed Γ u hu)
          (pairOp (shearFunctions Γ u hu z) (M u hu c)) j) := by
  letI := scalars Γ u hu
  refine ⟨Binary.order,tests_countable Γ u hu,?_,fun c =>
    ⟨ordinary_gap Γ u hu c,exchange_iff u hu c,fun _ hz => test_functions Γ u hu hz c⟩⟩
  apply (bad_countable Γ u hu).mono
  rintro c ⟨t,ht⟩ hc
  exact ht ((test_iff Γ u hu c).mp hc t)

#print axioms motion_interchange
#print axioms motion_witness
#print axioms solution
#print axioms exchange_iff
#print axioms isometry
#print axioms exact_exchange

end Seven
end Graviterra.Gaussian
end
