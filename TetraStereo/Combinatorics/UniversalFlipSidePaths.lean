import TetraStereo.Combinatorics.UniversalFlipSection
import TetraStereo.Combinatorics.UniversalFlipRadiusEdge
import TetraStereo.Combinatorics.UniversalFlipSegment

/-!
# The full positive-length space controls the path components

The side map is continuous and has a continuous section. Every fibre
is path connected. Consequently even a disconnected, nonconvex or
nonalgebraic set of length vectors has precisely the same path relation
as its inverse image. The hypotheses require positive admissible sides.
-/
namespace TetraStereo.Combinatorics.Universal.Flip.Cone
open HexagonStrip Set
open scoped unitInterval
noncomputable section

variable {n : ℕ}
def sides (p : Fin (n+3) → V) (i : Fin (n+3)) : ℝ := ‖p i-p (i+1)‖

theorem continuous_sides (n : ℕ) : Continuous (sides (n := n)) := by
  unfold sides
  fun_prop

theorem section_eq (l : Sides n) : sides (layout l) = l.val := funext (layout_sides l)

theorem positive_iff (l : Fin (n+3) → ℝ) (positive : ∀ i, 0 < l i) :
    (∃ p, sides p = l) ↔ Admissible l := by
  constructor
  · rintro ⟨p,rfl⟩ i
    exact ⟨positive i,no_long_edge p i⟩
  exact fun h => ⟨_,section_eq ⟨l,h⟩⟩

variable {D : Set (Fin (n+3) → ℝ)} {R : Set (Fin (n+3) → V)} {p q : Fin (n+3) → V}

theorem section_path (ad : ∀ l ∈ D, Admissible l)
    (maps : ∀ z ∈ R, sides z ∈ D)
    (into : ∀ l : Sides n, l.val ∈ D → layout l ∈ R)
    (reach : ∀ z ∈ R, ∀ l : Sides n, sides z = l.val → JoinedIn R z (layout l))
    (hp : p ∈ R) (hq : q ∈ R) :
    JoinedIn R p q ↔ JoinedIn D (sides p) (sides q) := by
  constructor
  · exact fun h => (h.map (continuous_sides n)).mono
      (by rintro _ ⟨z,hz,rfl⟩; exact maps z hz)
  rintro ⟨δ,inside⟩
  let f (t : I) : Sides n := ⟨δ t,ad _ (inside t)⟩
  have cf : Continuous f := δ.continuous.subtype_mk _
  let γ : Path (layout (f 0)) (layout (f 1)) :=
    ⟨⟨fun t => layout (f t),(layout_cont n).comp cf⟩,rfl,rfl⟩
  have mid : JoinedIn R (layout (f 0)) (layout (f 1)) :=
    ⟨γ,fun t => into _ (inside t)⟩
  exact (reach p hp (f 0) δ.source.symm).trans (mid.trans (reach q hq (f 1) δ.target.symm).symm)

theorem side_paths (ad : ∀ l ∈ D, Admissible l)
    (hp : sides p ∈ D) (hq : sides q ∈ D) :
    JoinedIn {z | sides z ∈ D} p q ↔ JoinedIn D (sides p) (sides q) := by
  refine section_path ad (fun _ hz => hz) (fun l hl => ?_) ?_ hp hq
  · change sides (layout l) ∈ D
    rw [section_eq]
    exact hl
  intro z hz l e
  have ne (i) : z i ≠ z (i+1) := sub_ne_zero.mp
    (norm_pos_iff.mp ((ad _ hz i).1))
  have h : sameEdges z (layout l) := fun i => congrFun ((section_eq l).trans e.symm) i
  apply (fixed_positive ne h).mono
  intro y hy
  change sides y ∈ D
  rw [show sides y = sides z from funext hy]
  exact hz

assert_kernel_only section_eq
assert_kernel_only positive_iff
assert_kernel_only section_path
assert_kernel_only side_paths

end
end TetraStereo.Combinatorics.Universal.Flip.Cone
