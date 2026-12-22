import TetraStereo.Gaussian.ScalarVisible

/-!
# Graviterra — an intrinsic test for rings and the sharp obstruction

On any selected family of Gaussian cuts, rank-complete the rational
observations. A reduced subring is normalized by the preserving
involutions exactly when every element has an observed graph. Hence
every element of such a ring differs from the shear by a bijection.

For invariance under just the raw cuts the precise test is membership
in the intersection closure of finite constructions. The same rank
obstruction follows.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable Reconstruction
variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {A : Type} (B : A → Frames I) (p : A → Tests I)
  {D : Subring (Reconstruction.End (model I u hu))}

theorem raw_normalized_iff (d : Normalizer.Reduced D) :
    Normalizer.Stable (endRing (selected u hu B p).inc) D ↔
      ∀ Y ∈ D, ScalarTerms.graph Y =
        meetsOf (selected u hu B p).finite (ScalarTerms.graph Y) := by
  rw [Reconstruction.normalized _ d]
  simp only [restricted_commutant (selected u hu B p).inc (selected u hu B p).lin]

theorem completed_normalized_iff (d : Normalizer.Reduced D) :
    Normalizer.Stable (endRing (selected u hu B p).inside) D ↔
      ∀ Y ∈ D, (selected u hu B p).completed.has (ScalarTerms.graph Y) :=
  Reconstruction.normalized_iff (selected u hu B p).inside (selected u hu B p).linear
    (selected u hu B p).closed d

theorem stable_raw_completed (d : Normalizer.Reduced D)
    (h : Normalizer.Stable (endRing (selected u hu B p).inc) D) :
    Normalizer.Stable (endRing (selected u hu B p).inside) D := by
  rw [Reconstruction.normalized _ d] at h ⊢
  intro Y hy T ht
  exact h Y hy T (fun {_} [_] {_} hp => ht (ScalarClosed.into _ _ hp))

theorem normalized_gap (d : Normalizer.Reduced D)
    (h : Normalizer.Stable (endRing (selected u hu B p).inside) D) :
    ∀ Y ∈ D, Gap (ranked (model I u hu)) Y (shear I u hu) :=
  fun _ hy => selected_gap u hu B p ((Reconstruction.normalized _ d).mp h _ hy)

theorem normalized_no_shear (d : Normalizer.Reduced D)
    (h : Normalizer.Stable (endRing (selected u hu B p).inside) D) :
    asLinear (shear I u hu) ∉ D := by
  intro hU
  have e := (completed_normalized_iff u hu B p d).mp h _ hU
  exact no_graph I u hu (bare_observed u hu (selected_le u hu B p e))

theorem moves_ring (d : Normalizer.Reduced D) (h : asLinear (shear I u hu) ∈ D) :
    ∃ g ∈ endRing (selected u hu B p).inside, g*g = 1 ∧ ∃ x ∈ D, g*x*g ∉ D := by
  by_contra! fixed
  exact normalized_no_shear u hu B p d (fun g hg e x hx => fixed g hg e x hx) h

theorem raw_moves_ring (d : Normalizer.Reduced D) (h : asLinear (shear I u hu) ∈ D) :
    ∃ g ∈ endRing (selected u hu B p).inc, g*g = 1 ∧ ∃ x ∈ D, g*x*g ∉ D := by
  by_contra! fixed
  apply normalized_no_shear u hu B p d _ h
  exact stable_raw_completed u hu B p d (fun g hg e x hx => fixed g hg e x hx)

#print axioms raw_normalized_iff
#print axioms completed_normalized_iff
#print axioms stable_raw_completed
#print axioms normalized_gap
#print axioms normalized_no_shear
#print axioms moves_ring
#print axioms raw_moves_ring

end Graviterra.Gaussian
end
