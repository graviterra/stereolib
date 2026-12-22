import TetraStereo.Gaussian.PrimaryMinimum
import Mathlib.Algebra.Module.Submodule.Map

/-!
# Graviterra — deriving the minimizer hypotheses on actual intersections

For old labels Y the rank of Y intersected with a fixed distinguished
subspace is supermodular. Its increment along inclusions is bounded by
the original rank increment. This gives order continuity without any
continuity hypothesis about intersections. If restriction preserves
joins the restricted rank is modular. Rank is required to be modular
only on distinguished labels, never on arbitrary subspaces.
-/

noncomputable section
namespace Graviterra.Primary.Minimum
open Filter Topology LinearMap

variable {L K V : Type*} [CompleteLattice L] [Field K] [AddCommGroup V] [Module K V]

structure Incidence (ρ : Submodule K V → ℝ) (L : Type*) [CompleteLattice L] where
  old : L → Submodule K V
  good : Submodule K V → Prop
  mono : Monotone ρ
  bot : ρ ⊥ = 0
  modular : ∀ {X Y}, good X → good Y → ρ (X ⊔ Y) + ρ (X ⊓ Y) = ρ X + ρ Y
  label : ∀ x, good (old x)
  inf : ∀ x y, old (x ⊓ y) = old x ⊓ old y
  sup : ∀ x y, old (x ⊔ y) = old x ⊔ old y
  cont : ContinuousOrder (fun x => ρ (old x))

namespace Incidence
variable {ρ : Submodule K V → ℝ} (D : Incidence ρ L) (S : Submodule K V)

def piece (x : L) := D.old x ⊓ S

def size (x : L) := ρ (D.piece S x)

def cuts := ∀ x, D.good (D.piece S x)

theorem old_mono : Monotone D.old := by
  intro x y h
  exact inf_eq_left.mp ((D.inf x y).symm.trans (congrArg D.old (inf_eq_left.mpr h)))

theorem nonneg (x : L) : 0 ≤ D.size S x := D.bot.ge.trans (D.mono bot_le)

theorem upper (x : L) : D.size S x ≤ ρ S := D.mono inf_le_right

theorem increasing : Monotone (D.size S) :=
  fun _ _ h => D.mono (inf_le_inf_right _ (D.old_mono h))

theorem meeting (x y : L) : D.piece S (x ⊓ y) = D.piece S x ⊓ D.piece S y := by
  rw [piece,D.inf,piece,piece]
  exact le_antisymm
    (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_right) inf_le_right))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))

theorem super (ok : D.cuts S) (x y : L) :
    D.size S x + D.size S y ≤ D.size S (x ⊔ y) + D.size S (x ⊓ y) := by
  unfold size
  rw [← D.modular (ok x) (ok y),D.meeting]
  exact add_le_add (D.mono (sup_le (inf_le_inf_right _ (D.old_mono le_sup_left))
    (inf_le_inf_right _ (D.old_mono le_sup_right)))) le_rfl

theorem exact (ok : D.cuts S)
    (joins : ∀ x y, D.piece S (x ⊔ y) = D.piece S x ⊔ D.piece S y) (x y : L) :
    D.size S (x ⊔ y) + D.size S (x ⊓ y) = D.size S x + D.size S y := by
  unfold size
  rw [joins,D.meeting,D.modular (ok x) (ok y)]

theorem nested (ok : D.cuts S) {x y : L} (h : x ≤ y) :
    D.size S y - D.size S x ≤ ρ (D.old y) - ρ (D.old x) := by
  have t := D.modular (D.label x) (ok y)
  have inc := D.old_mono h
  have e : D.old x ⊓ D.piece S y = D.piece S x := by
    rw [piece,piece,← inf_assoc,inf_eq_left.mpr inc]
  rw [e] at t
  have b := D.mono (show D.old x ⊔ D.piece S y ≤ D.old y from sup_le inc inf_le_left)
  unfold size
  linarith only [t,b]

theorem continuous (ok : D.cuts S) : ContinuousOrder (D.size S) := by
  constructor
  · intro u hu
    have lt := (D.cont.up u hu).sub_const (ρ (D.old (⨆ n, u n)))
    rw [sub_self] at lt
    have low := lt.add_const (D.size S (⨆ n, u n))
    rw [zero_add] at low
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
    · intro n
      dsimp only
      linarith only [D.nested S ok (le_iSup u n)]
    exact fun n => D.increasing S (le_iSup u n)
  intro u hu
  have lt := (D.cont.down u hu).sub_const (ρ (D.old (⨅ n, u n)))
  rw [sub_self] at lt
  have high := lt.add_const (D.size S (⨅ n, u n))
  rw [zero_add] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds high
  · exact fun n => D.increasing S (iInf_le u n)
  intro n
  dsimp only
  linarith only [D.nested S ok (iInf_le u n)]

theorem fixed (ok : D.cuts S) (g : L ≃o L) (u : V ≃ₗ[K] V)
    (onOld : ∀ x, D.old (g x) = (D.old x).map u.toLinearMap)
    (same : S.map u.toLinearMap = S)
    (preserve : ∀ Y, D.good Y → ρ (Y.map u.toLinearMap) = ρ Y) (x : L) :
    D.size S (g x) = D.size S x := by
  unfold size
  rw [← preserve _ (ok x)]
  rw [piece,piece,onOld,Submodule.map_inf _ u.injective,same]

end Incidence
end Graviterra.Primary.Minimum

#print axioms Graviterra.Primary.Minimum.Incidence.super
#print axioms Graviterra.Primary.Minimum.Incidence.exact
#print axioms Graviterra.Primary.Minimum.Incidence.continuous
#print axioms Graviterra.Primary.Minimum.Incidence.fixed
