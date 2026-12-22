import TetraStereo.Gaussian.ScalarEquality
import TetraStereo.Gaussian.ScalarMaximal

/-!
# Graviterra — joint quantitative conclusions on Gaussian histories

The theorem is uniform over all weighted probes and their completed
diagram. Every arity and every finite set of ordinary dyadic parameters
is allowed. Testing the fixed space on any such input attains equality.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable
variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {L J K : Type} [Fintype L] [Fintype J] [Fintype K]
  {P : Set (L → V I u hu)} (hp : (observed I u hu).has P) (i o : J → L) (k : K → L)

def reading (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
    (P : Set (L → V I u hu)) (i o : J → L) (k : K → L) :=
  score (ranked (model I u hu)) P i o k

def cost (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
    (P : Set (L → V I u hu)) (i : J → L) :=
  (ranked (model I u hu)).G.d (select i '' P)

include hp

theorem rank_errors (s : Finset Dyadic.Field2) :
    (∑ c ∈ s, |reading u hu P i o k (action I u hu c) -
        reading u hu P i o k (shear I u hu)|) ≤ cost u hu P i ∧
      cost u hu P i ≤ (Fintype.card J : ℝ) := by
  refine ⟨?_,bound (Hat.ranks _) (image_has (select_has (ambient _).alg i)
    ((experiment I u hu).old hp))⟩
  simpa only [reading,cost,Cubic.orbit,pow_zero,pow_one] using
    (experiment I u hu).errors i o k hp s

theorem mean_error (s : Finset Dyadic.Field2) (hs : s.Nonempty) :
    |(∑ c ∈ s, reading u hu P i o k (action I u hu c)) / s.card -
      reading u hu P i o k (shear I u hu)| ≤ cost u hu P i / s.card :=
  ScalarPencil.mean_error _ s hs _ _ (rank_errors u hu hp i o k s).1

theorem attained (s : Finset Dyadic.Field2) (hs : 1 ∈ s) :
    (∑ c ∈ s, |reading u hu P id id id (action I u hu c) -
      reading u hu P id id id (shear I u hu)|) = cost u hu P id ∧
    |(∑ c ∈ s, reading u hu P id id id (action I u hu c)) / s.card -
      reading u hu P id id id (shear I u hu)| = cost u hu P id / s.card := by
  have e (x) : action I u hu 1 x = x := by rw [map_one]; rfl
  simpa only [reading,cost,Cubic.orbit,pow_zero,pow_one] using
    (experiment I u hu).attains hp e s hs

#print axioms rank_errors
#print axioms mean_error
#print axioms attained

end Graviterra.Gaussian
end
