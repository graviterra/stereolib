import TetraStereo.Gaussian.ScalarSingleCountable
import TetraStereo.Gaussian.ScalarSingleDistance

/-!
# Graviterra — sensitivity of one-operator observations

A countable list of scalar observations gives an exact test for every
uniform tolerance. Two different quantities control the error. Each
output coordinate costs at most the list tolerance. Each use of the
unknown operator costs at most the normalized rank of the difference.
If one graph was already observable, a single output and a single use
recover that normalized rank.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set ScalarMeets ScalarTerms ScalarTable
variable {V : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {X Y : V →+ V}

def Tolerance (S : Space V κ) (D : Old V) (X Y : V →+ V) (δ : ℝ) : Prop :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → V)}, D.has P →
    ∀ (i o : J → I) (k : K → I), |score S P i o k X - score S P i o k Y| ≤
      min (Fintype.card K * δ)
        (Fintype.card J * (ScalarTable.dist S (ScalarTerms.graph X) (ScalarTerms.graph Y) / 2))

theorem calibrated (T : Ranks H) (hd : InAmbient H D) (dense : ScalarTable.Dense S D) :
    ∃ p : (n : ℕ) → ℕ → Set (Sorts Unit n → V), (∀ n j, D.has (p n j)) ∧
      ∀ (X Y : V →+ V), H.alg.has (ScalarTerms.graph X) → H.alg.has (ScalarTerms.graph Y) →
        ∀ δ : ℝ, (∀ n j, |value S (p n j) X X - value S (p n j) Y Y| ≤ δ) ↔
          Tolerance S D X Y δ := by
  obtain ⟨p,hp,r⟩ := countable_tests T hd dense
  refine ⟨p,hp,?_⟩
  intro X Y hx hy δ
  rw [r X Y hx hy δ]
  constructor
  · intro a I J K _ _ _ P hp i o k
    exact le_min (arity_error T hd hx hy a hp i o k) (equation_error T hx hy (hd hp) i o k)
  intro a I J _ _ P hp i o k
  have b := (a hp i o (fun _ : Unit => k)).trans (min_le_left _ _)
  simpa only [Fintype.card_unit,Nat.cast_one,one_mul] using b

theorem visible_bound (T : Ranks H) (hd : InAmbient H D) (hx : D.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) {δ : ℝ} (a : UnaryError S D X Y δ) :
    ScalarTable.dist S (ScalarTerms.graph X) (ScalarTerms.graph Y) / 2 ≤ δ := by
  have b := a hx (fun _ : Unit => false) (fun _ => true) false
  rw [attained T (hd hx) hy] at b
  exact (le_abs_self _).trans b

theorem visible_iff (T : Ranks H) (hd : InAmbient H D) (hx : D.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) : Agrees S D X Y ↔ X = Y := by
  constructor
  · intro a
    have bound := visible_bound T hd hx hy
      (unary_error_zero.mpr ((agrees_iff_unary T hd (hd hx) hy).mp a))
    have e := dist_zero T (hd hx) hy (by linarith only [bound])
    apply AddMonoidHom.ext
    intro x
    have g : ScalarLift.pair x (X x) ∈ ScalarTerms.graph Y := e.subset rfl
    exact Eq.symm g
  rintro rfl
  exact Agrees.refl _ _ _

#print axioms calibrated
#print axioms visible_bound
#print axioms visible_iff

end Graviterra.ScalarSingle
end
