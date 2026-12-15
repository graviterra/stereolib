import TetraStereo.Combinatorics.UniversalFlipNetwork

/-!
# Completing a triangle to a tetrahedron with one auxiliary label
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone
open HexagonStrip Set
variable {A : Type}

abbrev Tri (A : Type) := Fin 3 → A

def cone (e : Tri A) : Tree.Block (Option A) :=
  ![none,some (e 0),some (e 1),some (e 2)]

noncomputable def dist (p : A → V) (e : Tri A) (i j : Fin 3) : ℝ :=
  ‖p (e i) - p (e j)‖^2

def Along (B : List (Tri A)) (R : Set (A → V)) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, ∀ t : unitInterval, ∀ z : A → V,
    (∀ e ∈ B, dist z e = blend (dist p e) (dist q e) t) → z ∈ R

def Edges (B : List (Tri A)) (R : Set (A → V)) : Prop :=
  ∀ p ∈ R, ∀ e ∈ B.dropLast, p (e 0) ≠ p (e 1)

end TetraStereo.Combinatorics.Universal.Flip.Cone
