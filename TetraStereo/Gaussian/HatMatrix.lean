import TetraStereo.Gaussian.HatImage
import TetraStereo.Gaussian.HatMaps
import TetraStereo.Gaussian.HatEnd
import Mathlib.Algebra.BigOperators.Pi

/-!
# Graviterra — simultaneous matrix presentations of arithmetic hats

Present every stage subgroup as a square image. Each matrix entry lifts
to the quotient. A map commuting with these individual lifts preserves
the image of the whole matrix, hence every arithmetic hat.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function

variable {S : System} {I J : Type}

/-- Every stage is presented over one cyclic ring, with the modulus
allowed to change with the stage. -/
def Presented (S : System) : Prop := ∀ n, ∃ m, Presents m (S.V n)

variable [DecidableEq I]

def entry (F : Maps S I J) (i : I) (j : J) : Operators S := fun n =>
  (Pi.evalAddMonoidHom (fun _ : J => S.V n) j).comp
    ((F n).comp (AddMonoidHom.single (fun _ : I => S.V n) i))

variable [Fintype I]

def matrixAction (F : Maps S I J) (x : I → Space S) (j : J) :=
  ∑ i, liftEnd S (entry F i j) (x i)

theorem matrix_compatible (F : Maps S I J) : Compatible F (matrixAction F) := by
  intro f
  funext j
  let r : I → Raw S := fun i n w => F n (Pi.single i (f n w i)) j
  change (∑ i, realize S (r i)) = realize S (fun n w => F n (f n w) j)
  rw [← map_sum]
  apply congrArg (realize S)
  funext n w
  rw [Finset.sum_apply, Finset.sum_apply]
  change (∑ i, F n (Pi.single i (f n w i)) j) = _
  rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]

theorem matrix_presentation (h : Presented S) (P : Label S I) :
    ∃ F : Maps S I I, hat P = range (matrixAction F) := by
  have hi (n) : ∃ T : (I → S.V n) →+ (I → S.V n), T.range = P n := by
    obtain ⟨m,hm⟩ := h n
    exact (hm.power I).image (P n)
  choose F hF using hi
  have he : push F ⊤ = P := funext fun n => (F n).range_eq_map.symm.trans (hF n)
  refine ⟨F,?_⟩
  rw [← he,hat_push F (matrix_compatible F),hat_top,image_univ]

omit [DecidableEq I] in
theorem matrix_preserve (h : Presented S) (T : AddMonoid.End (Space S))
    (hc : ∀ A : Operators S, ∀ x, T (liftEnd S A x) = liftEnd S A (T x))
    (P : Label S I) (x : I → Space S) (hx : x ∈ hat P) : T ∘ x ∈ hat P := by
  classical
  obtain ⟨F,he⟩ := matrix_presentation h P
  rw [he] at hx ⊢
  obtain ⟨y,rfl⟩ := hx
  refine ⟨T ∘ y,funext fun j => ?_⟩
  change (∑ i, liftEnd S (entry F i j) (T (y i))) =
    T (∑ i, liftEnd S (entry F i j) (y i))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (hc _ _).symm

#print axioms matrix_compatible
#print axioms matrix_presentation
#print axioms matrix_preserve

end Graviterra.Hat
