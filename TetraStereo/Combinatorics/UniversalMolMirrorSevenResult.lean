import TetraStereo.Combinatorics.UniversalMolMirrorSevenSites
import TetraStereo.Combinatorics.UniversalMolMirrorSevenPlane
import TetraStereo.Combinatorics.UniversalMolMirrorSevenLengths
import TetraStereo.Combinatorics.UniversalMolMirrorSevenEmbed
import TetraStereo.Combinatorics.UniversalMolMirrorSevenCensus
import TetraStereo.Combinatorics.UniversalMolMirrorSigned

/-!
# Mirror symmetry of the sites fails for the connected linkage

The three gate marks can be erased entirely for the negative result.
The equal-leg distances force the marks back, their centroids force the
reflection plane, and two gate returns rule out the induced exchange.
The distances are not inputs to those return experiments.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
open HexagonStrip MolIdeal

def preservesLinks (i j x y : Vertex) := decide (adj false i j → adj false x y)

theorem chiral : ¬Symmetric preservesLinks pose := by
  rintro ⟨σ,l,g,iso,e⟩
  have edges (x y : Vertex) : adj false x y → adj false (σ x) (σ y) :=
    of_decide_eq_true (l x y)
  have d (x y : Vertex) :
      ‖pose x-pose y‖^2 = ‖pose (σ x)-pose (σ y)‖^2 := by
    rw [← e,← e,← dist_eq_norm,← dist_eq_norm,iso.1.dist_eq]
  have forced := plane_forced σ iso (preserves_mark σ edges d) e
  subst g
  apply no_exchange σ edges
  intro x
  have eq := distinct ((e x).symm.trans (mirror_pose x))
  rw [eq]
  rfl

def network : Deck.Paint Vertex := fun i j => if adj false i j then 1 else 0

theorem no_pairing : ¬Deck.paired network network pose pose := by
  rintro ⟨σ,l,h⟩
  apply chiral
  refine ⟨σ,fun i j => decide_eq_true ?_,h⟩
  intro edge
  by_contra missing
  have val := l i j
  simp [network,edge,missing] at val

theorem detects :
    Deck.signed network pose ≠ 0 ∧
    Centered.signature false network pose ≠ Centered.signature true network pose :=
  ⟨fun h => no_pairing ((Deck.zero_iff distinct).mp h),
    fun h => no_pairing ((Centered.signature_iff distinct distinct).mp h)⟩

theorem merged (p : Role → V) :
    Centered.signature false (paint false) (p ∘ Prod.fst) =
      Centered.signature false (paint true) (p ∘ Prod.fst) ∧
    ¬Deck.direct (paint false) (paint true) (p ∘ Prod.fst) (p ∘ Prod.fst) :=
  ⟨centered_equal p,fun h => no_common (direct_induces h)⟩

theorem separation :
    Function.Injective pose ∧ Symmetric sameMark pose ∧ ¬Symmetric preservesLinks pose ∧
    (∀ w, ∃ u, CompatibleStart u w) ∧
    ¬∃ u, CompatibleStart u first ∧ CompatibleStart u second :=
  ⟨distinct,points,chiral,individual,two⟩

assert_kernel_only chiral
assert_kernel_only detects
assert_kernel_only merged
assert_kernel_only separation
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven

