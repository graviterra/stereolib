import TetraStereo.Combinatorics.UniversalPlaneBandDecision
import TetraStereo.Combinatorics.UniversalPlaneLattice
import TetraStereo.Combinatorics.UniversalAtlasPrescribed

/-!
# What the five-label theorem leaves to choose

Even with only squared-distance readings, existence of one completion
and one set of bits satisfying all five-site tests contains ordinary
three-literal satisfiability. The same instances have small integer
witnesses after scaling. The spatial statements concern the full table,
with every ordering and every zero-volume bit retained.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
open NAE

def Five {I : Type} (es : List (Link I)) :=
  ∃ D : I → I → ℝ, (∀ e ∈ es, D e.1 e.2.1 = (e.2.2:ℝ)) ∧
    ∃ b, Atlas.Oriented D [] b 5

theorem embedded_five {I : Type} (es : List (Link I)) : Embedded es ↔ Five es := by
  rw [Five,← Atlas.partial_five]
  simp [Embedded,Realizes]

theorem bandM_five {n m : ℕ} (C : Fin m → Clause n) :
    (bandM C (41/16) (41/16)).out = true ↔ Five (links C) := by
  rw [← embedded_five,links_iff,bandM_iff]
  norm_num

variable {n m : ℕ} (C : Fin m → Clause n)

theorem sat_five : Three.Sat C ↔ Five (instance3 C) :=
  (reduction3 C).trans (embedded_five _)

theorem integer_five :
    Five (instance3 C) ↔ IntegerEmbedded (4*(n+7*m+2)) (integerGraph C) :=
  (sat_five C).symm.trans (integer3 C)

theorem decide3 :
    (bandM (fun j => (Three.expand C).get j) (41/16) (41/16)).out = true ↔ Three.Sat C :=
  (bandM_five _).trans (sat_five C).symm

assert_kernel_only embedded_five
assert_kernel_only bandM_five
assert_kernel_only sat_five
assert_kernel_only integer_five
assert_kernel_only decide3
end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
