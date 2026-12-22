import TetraStereo.Gaussian.ScalarCoefficients
import TetraStereo.Gaussian.ScalarIntrinsic

/-!
# Graviterra — the countable field detected by a Gaussian test family

We work with any selected subfamily of the actual tests. No equality
between the central rings of different subfamilies is presumed. The
field of visible constants is exactly the ordinary actions commuting
with all involutions preserving that family's completed observations.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Set Hat Shear ScalarTerms ScalarTable ScalarGenerated Reconstruction

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

def visible := coefficients (action I u hu) (observed I u hu)

theorem visible_iff (c : Dyadic.Field2) : c ∈ visible I u hu ↔
    (observed I u hu).has (ScalarTerms.graph (action I u hu c)) :=
  coefficient_graph _ (ScalarGenerated.incl (data u hu (codes I)))
    (contains_observed I u hu).linear (contains_observed I u hu).rankClosed c

theorem visible_countable : (↑(visible I u hu) : Set Dyadic.Field2).Countable := by
  obtain ⟨bad,hb,f⟩ := witnesses u hu (codes I)
  apply hb.mono
  intro c hc
  by_contra h
  obtain ⟨J,w⟩ := f c h
  exact no_partner_graph u hu w ((visible_iff I u hu c).mp hc)

variable {I} {A : Type} (B : A → Frames I) (p : A → Tests I)

def selected : Reconstruction.Raw (model I u hu) where
  tests := range (fun a => hat (testLabel (B a) (p a) Unit u hu))
  valid := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,rfl⟩

theorem selected_le {K : Type} [Fintype K] {P : Set (K → V I u hu)}
    (hp : (selected u hu B p).completed.has P) : (bare I u hu).has P := by
  have h := contains_bare I u hu
  apply (selected u hu B p).minimal h.linear h.rankClosed _ hp
  rintro _ ⟨a,rfl⟩
  exact h.scores (B a) (p a)

def fieldOf := coefficients (action I u hu) (selected u hu B p).completed
def rawField := coefficients (action I u hu) (selected u hu B p).finite

theorem fieldOf_iff (c : Dyadic.Field2) : c ∈ fieldOf u hu B p ↔
    (selected u hu B p).completed.has (ScalarTerms.graph (action I u hu c)) :=
  coefficient_completed _ _ c

theorem recovered_by_involutions (c : Dyadic.Field2) : c ∈ fieldOf u hu B p ↔
    ∀ g ∈ endRing (selected u hu B p).inside, g*g = 1 →
      Commute (asLinear (action I u hu c)) g :=
  coefficient_fixed _ _ c

theorem raw_recovered_by_involutions (c : Dyadic.Field2) : c ∈ rawField u hu B p ↔
    ∀ g ∈ endRing (selected u hu B p).inc, g*g = 1 →
      Commute (asLinear (action I u hu c)) g :=
  coefficient_fixed _ _ c

theorem raw_le : rawField u hu B p ≤ fieldOf u hu B p := coefficient_le _ _

theorem field_le : fieldOf u hu B p ≤ visible I u hu := by
  intro c hc
  exact (visible_iff I u hu c).mpr (bare_observed u hu
    (selected_le u hu B p ((fieldOf_iff u hu B p c).mp hc)))

theorem field_countable : (↑(fieldOf u hu B p) : Set Dyadic.Field2).Countable :=
  (visible_countable I u hu).mono (field_le u hu B p)

theorem raw_countable : (↑(rawField u hu B p) : Set Dyadic.Field2).Countable :=
  (field_countable u hu B p).mono (raw_le u hu B p)

theorem selected_gap {Y : V I u hu → V I u hu}
    (h : CommutesWith (selected u hu B p).completed ℚ Y) :
    Gap (ranked (model I u hu)) Y (shear I u hu) :=
  old_gap u hu (selected_le u hu B p (((selected u hu B p).completed_commutant Y).mp h))

#print axioms visible_iff
#print axioms visible_countable
#print axioms selected_le
#print axioms fieldOf_iff
#print axioms recovered_by_involutions
#print axioms raw_recovered_by_involutions
#print axioms raw_le
#print axioms field_countable
#print axioms raw_countable
#print axioms selected_gap

end Graviterra.Gaussian
end
