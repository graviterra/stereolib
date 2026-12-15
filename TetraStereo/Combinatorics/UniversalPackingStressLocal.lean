import TetraStereo.Combinatorics.UniversalPackingStress

/-!
# Independence on an open hemisphere

At each site only those bonds pointing strictly to one side of a
plane through the site are tested for linear independence.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace

namespace Net
variable {I : Type} [Fintype I] {G : Net I} {p : I → V}

def FreeStars (G : Net I) (p : I → V) : Prop :=
  ∀ (i : I) (d : V) (w : I → ℝ), (∀ j, w j ≠ 0 → G.edge i j ∧ ⟪d,p j-p i⟫_ℝ < 0) →
    (∑ j, w j • (p j-p i)) = 0 → ∀ j, w j = 0

theorem Nonacute.freeStars (h : G.Nonacute p) : G.FreeStars p := by
  intro i d w onEdge eq j
  by_contra e
  refine exposed_force (p:=p) (i:=i) (w:=fun _ => w) d ?_ ⟨j,e⟩ ?_ eq
  · exact fun a b ea eb => h i a b (onEdge a ea).1 (onEdge b eb).1
  intro k ek
  have a := (onEdge k ek).2
  rw [inner_sub_right] at a
  exact sub_neg.mp a

assert_kernel_only Nonacute.freeStars
end Net
end TetraStereo.Combinatorics.Universal.Packing
