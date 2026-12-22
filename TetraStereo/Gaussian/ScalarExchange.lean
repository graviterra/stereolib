import TetraStereo.Gaussian.ScalarLift
import Mathlib.Algebra.Module.Prod

/-!
# Graviterra — simultaneous exchange of named operators by an involution

On two copies of the model, an isomorphism realizing an exchange makes an
involution. This is the last algebraic step of the scalar exchange in
CONJUGACY.md. The identification of the function model with a double and
the calculation of ranks in its two interpretations are written arguments.
-/

noncomputable section
namespace Graviterra.ScalarExchange

open Set Function Cardinal Graviterra.ScalarFibres Graviterra.ScalarLift
open scoped Cardinal

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

def swapWith (g : V ≃ₗ[K] V) : (V × V) ≃ₗ[K] (V × V) where
  toFun x := (g.symm x.2, g x.1)
  invFun x := (g.symm x.2, g x.1)
  left_inv x := Prod.ext (g.symm_apply_apply x.1) (g.apply_symm_apply x.2)
  right_inv x := Prod.ext (g.symm_apply_apply x.1) (g.apply_symm_apply x.2)
  map_add' x y := Prod.ext (map_add g.symm x.2 y.2) (map_add g x.1 y.1)
  map_smul' k x := Prod.ext (map_smul g.symm k x.2) (map_smul g k x.1)

theorem twice (g : V ≃ₗ[K] V) : Involutive (swapWith g) :=
  fun x => Prod.ext (g.symm_apply_apply x.1) (g.apply_symm_apply x.2)

def double (F : V → V) (x : V × V) : V × V := (F x.1, F x.2)

def onBoth (P : Set (I → V)) (v : I → V × V) : Prop :=
  Prod.fst ∘ v ∈ P ∧ Prod.snd ∘ v ∈ P

theorem transport (g : V ≃ₗ[K] V) (F G : V → V)
    (h₁ : ∀ v, g (F v) = G (g v)) (h₂ : ∀ v, g (G v) = F (g v)) (x : V × V) :
    swapWith g (double F x) = double G (swapWith g x) := by
  refine Prod.ext ?_ (h₁ _)
  change g.symm (F x.2) = G (g.symm x.2)
  apply g.injective
  rw [h₂, g.apply_symm_apply, g.apply_symm_apply]

theorem fixed (g : V ≃ₗ[K] V) (P : Set (I → V))
    (h : ∀ u, u ∈ P ↔ g ∘ u ∈ P) (v : I → V × V) :
    onBoth P v ↔ onBoth P (swapWith g ∘ v) := by
  have back (u) : u ∈ P ↔ g.symm ∘ u ∈ P := by
    rw [h (g.symm ∘ u)]
    have e : g ∘ (g.symm ∘ u) = u := funext fun i => g.apply_symm_apply _
    rw [e]
  exact (and_comm.trans (and_congr (back _) (h _)))

variable {κ : Cardinal.{0}} {D : Language} (M N : Model D V κ)

/-- Matching the two orientations of the operator pairs at once is
essential. A lift of the forward direction alone need not exchange them. -/
theorem exchange (L : LinearLanguage M N K) (hκ : ℵ₀ < κ)
    (hv : #(V ⊕ V) ≤ κ) (F G : J → V → V)
    (fwd : ∀ j, Named M N (F j) (G j)) (rev : ∀ j, Named M N (G j) (F j)) :
    ∃ h : (V × V) ≃ₗ[K] (V × V), Involutive h ∧
      (∀ j x, h (double (F j) x) = double (G j) (h x)) ∧
      (∀ j x, h (double (G j) x) = double (F j) (h x)) ∧
      ∀ {I : Type} [Fintype I] (P : D.Pred I), M.ev P = N.ev P →
        ∀ v, onBoth (M.ev P) v ↔ onBoth (M.ev P) (h ∘ v) := by
  have named : ∀ i, Named M N (Sum.elim F G i) (Sum.elim G F i) := by
    rintro (j|j)
    · exact fwd j
    · exact rev j
  obtain ⟨g,hg,he⟩ := ScalarLift.lift M N K L hκ hv (Sum.elim F G) (Sum.elim G F) named
  refine ⟨swapWith g, twice g, fun j => transport g _ _ (he (.inl j)) (he (.inr j)),
    fun j => transport g _ _ (he (.inr j)) (he (.inl j)), ?_⟩
  intro I _ P hP
  apply fixed
  intro u
  have h := hg P u
  rw [← hP] at h
  exact h

/-- A central scalar can never be the image of a moved operator
under a conjugator preserving the class of all ambient maps. -/
theorem obstruction {Z : Type} (ambient : Set (Z → Z)) (U C L : Z → Z) (g : Z ≃ Z)
    (moved : ∃ x, L (U x) ≠ U (L x)) (inner : L ∈ ambient)
    (central : ∀ T ∈ ambient, ∀ x, T (C x) = C (T x))
    (conj : ∀ x, g (U x) = C (g x)) :
    ¬ ∀ T ∈ ambient, g ∘ T ∘ g.symm ∈ ambient := by
  intro preserves
  obtain ⟨x,hx⟩ := moved
  apply hx
  apply g.injective
  have h := central _ (preserves L inner) (g x)
  rw [← conj] at h
  simpa only [comp_apply, Equiv.symm_apply_apply, ← conj] using h

#print axioms exchange
#print axioms obstruction
#print axioms transport
#print axioms fixed

end Graviterra.ScalarExchange
