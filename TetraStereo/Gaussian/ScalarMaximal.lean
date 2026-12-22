import TetraStereo.Gaussian.ScalarObserved
import TetraStereo.Gaussian.ScalarResolvent

/-!
# Graviterra — maximal separation on the Gaussian function model

Every old total graph, and every central arithmetic operator, differs
from the shear by a bijection. The statement for the ordinary field
allows any 2-adic fraction. It has no exceptional set.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable ScalarGenerated
variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

theorem experiment :
    Setup (ambient (model I u hu)) (observed I u hu) (fun c => action I u hu c) Cubic.q
      (Cubic.orbit (shear I u hu)) :=
  Cubic.setup (dyadic I u hu) _ _ (incl (data u hu (codes I))) (regular I u hu)
    (cuber_bijective I u hu) (cuber_shear I u hu)
    (keep_shear u hu (codes I)) (keep_cuber u hu (codes I))

variable {I} {P : Set (Bool → V I u hu)} {Y : V I u hu → V I u hu}

theorem old_relation (h : (observed I u hu).has P) (v : verticalZero P) :
    P ∩ ScalarTerms.graph (shear I u hu) = {0} := by
  simpa only [Cubic.orbit,pow_zero,pow_one] using (experiment I u hu).old_disjoint h v

theorem observed_gap (h : (observed I u hu).has (ScalarTerms.graph Y)) :
    Gap (ranked (model I u hu)) Y (shear I u hu) := by
  simpa only [Cubic.orbit,pow_zero,pow_one] using (experiment I u hu).old_gap h

theorem old_gap (h : (bare I u hu).has (ScalarTerms.graph Y)) :
    Gap (ranked (model I u hu)) Y (shear I u hu) :=
  observed_gap u hu (bare_observed u hu h)

omit [Module ℚ (V I u hu)] in
theorem central_gap (h : Central (ambient (model I u hu)) Y) :
    Gap (ranked (model I u hu)) Y (shear I u hu) := by
  letI := scalars I u hu
  simpa only [Cubic.orbit,pow_zero,pow_one] using (experiment I u hu).central_gap h
variable (I)

omit [Module ℚ (V I u hu)] in
theorem ordinary_gap (c : Dyadic.Field2) :
    Gap (ranked (model I u hu)) (action I u hu c) (shear I u hu) :=
  central_gap u hu ⟨Dyadic.arithmetic (dyadic I u hu) c,
    fun _ h => Dyadic.ordinary_central (dyadic I u hu) c h⟩

theorem no_graph : ¬ (observed I u hu).has (ScalarTerms.graph (shear I u hu)) := by
  intro h
  have hd := (observed_gap u hu h).distance
  rw [ScalarTable.dist_self] at hd
  norm_num at hd

variable {I}

theorem no_partner_graph {c : Dyadic.Field2} {J : V I u hu ≃ₗ[ℚ] V I u hu}
    (w : Witness u hu (codes I) c J) :
    ¬ (observed I u hu).has (ScalarTerms.graph (action I u hu c)) := by
  intro h
  have he : (fun x => action I u hu c x) = shear I u hu := by
    funext x
    exact J.injective ((w.commutes h x).trans (w.forward x).symm)
  exact no_graph I u hu (he ▸ h)

#print axioms experiment
#print axioms old_relation
#print axioms old_gap
#print axioms central_gap
#print axioms ordinary_gap
#print axioms no_graph
#print axioms no_partner_graph

end Graviterra.Gaussian
end
