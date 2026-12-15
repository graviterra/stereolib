import Mathlib.Analysis.Convex.PathConnected
import TetraStereo.Combinatorics.UniversalFlipSpokeOpen
import TetraStereo.Combinatorics.UniversalFlipSpokes
import TetraStereo.Combinatorics.UniversalFlipSelect
import TetraStereo.Combinatorics.UniversalFlipTrim

/-!
# An exact realizability and motion theorem with nonbonded lower bounds

The distinguished site can be any one vertex fixed by cyclic labelling.
Every other site may have its own exclusion radius from that site.
All sides here are ordinary lengths. No mutual exclusions between
the remaining nonadjacent sites are inferred.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone
open HexagonStrip Set
noncomputable section
variable {n : ℕ} {p q : Fin (n+3) → V} {d l h : Fin (n+3) → ℝ}

theorem fixed_far (hl : Admissible l)
    (a : sides p = l) (b : sides q = l) (u : Far d p) (v : Far d q) :
    JoinedIn {z | sides z = l ∧ Far d z} p q := by
  have prep (w : Fin (n+3) → V) (e : sides w = l) (f : Far d w) :
      ∃ z, JoinedIn {y | sides y = l ∧ Far d y} w z ∧ Spokes (cycle n) z := by
    have ne (i) : w i ≠ w (i+1) := by
      have pos : 0 < sides w i := by rw [e]; exact (hl i).1
      exact sub_ne_zero.mp (norm_pos_iff.mp pos)
    obtain ⟨z,m,g⟩ := open_far ne
    refine ⟨z,m.mono (fun y hy => ⟨?_,fun i => (f i).trans (hy.2 i)⟩),g⟩
    exact (show sides y = sides w from funext hy.1).trans e
  obtain ⟨x,left,sx⟩ := prep p a u
  obtain ⟨y,right,sy⟩ := prep q b v
  have mid := cone_motion (cycle_built n) (fixed_far_along l d)
    left.target_mem right.target_mem sx sy
  exact left.trans ((mid.mono (fun _ h => h.1)).trans right.symm)

def screened (d : Fin (n+3) → ℝ) (D : Set (Fin (n+3) → ℝ)) : Set (Fin (n+3) → V) :=
  {z | sides z ∈ D ∧ Far d z}

def feasibleSides (d : Fin (n+3) → ℝ) (D : Set (Fin (n+3) → ℝ)) :
    Set (Fin (n+3) → ℝ) := {x | x ∈ D ∧ Admissible x ∧ ArcFloor d x}

theorem projected {D : Set (Fin (n+3) → ℝ)} (pos : ∀ x ∈ D, ∀ i, 0 < x i)
    (hp : p ∈ screened d D) : sides p ∈ feasibleSides d D := by
  exact ⟨hp.1,fun i => ⟨pos _ hp.1 i,no_long_edge _ _⟩,hp.2.arcs⟩

theorem radial_motion {D : Set (Fin (n+3) → ℝ)} (pos : ∀ x ∈ D, ∀ i, 0 < x i)
    (hp : p ∈ screened d D) (hq : q ∈ screened d D) :
    JoinedIn (screened d D) p q ↔ JoinedIn (feasibleSides d D) (sides p) (sides q) := by
  refine section_path (fun _ h => h.2.1) (fun _ h => projected pos h) ?_ ?_ hp hq
  · intro x hx
    exact ⟨by rw [section_eq]; exact hx.1,(far_layout x).mpr hx.2.2⟩
  intro z hz x eq
  have arc := hz.2.arcs
  rw [eq] at arc
  apply (fixed_far x.property eq (section_eq x) hz.2 ((far_layout x).mpr arc)).mono
  intro y hy
  exact ⟨by rw [hy.1,← eq]; exact hz.1,hy.2⟩

theorem convex_motion {D : Set (Fin (n+3) → ℝ)} (pos : ∀ x ∈ D, ∀ i, 0 < x i)
    (conv : Convex ℝ D) :
    JoinedIn (screened d D) p q ↔ p ∈ screened d D ∧ q ∈ screened d D := by
  refine ⟨fun m => m.mem,fun h => (radial_motion pos h.1 h.2).mpr ?_⟩
  have c : Convex ℝ (feasibleSides d D) :=
    conv.inter ((sides_convex n).inter (arc_convex d))
  exact (c.isPathConnected ⟨_,projected pos h.1⟩).joinedIn _ (projected pos h.1) _ (projected pos h.2)

theorem maximal_pose (pos : ∀ i, 0 < l i) (ord : l ≤ h)
    (ok : ∀ i, l i + h i ≤ ∑ j, h j) :
    ∃ p, sides p ∈ Icc l h ∧ ∀ i, ‖p 0-p i‖ = radius h i.val := by
  obtain ⟨r,ad,b,eq⟩ := trim l h pos ord ok
  refine ⟨layout ⟨r,ad⟩,?_,fun i => (layout_radius ⟨r,ad⟩ i).trans (eq _)⟩
  rw [section_eq]
  exact ⟨fun i => (b i).1,fun i => (b i).2⟩

theorem radial_iff (pos : ∀ i, 0 < l i) (ord : l ≤ h) :
    (screened d (Icc l h)).Nonempty ↔ (∀ i, l i + h i ≤ ∑ j, h j) ∧ ArcFloor d h := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨(select_iff l h pos ord).mp ⟨x,fun i => ⟨hx.1.1 i,hx.1.2 i⟩⟩,
      hx.2.arcs.mono hx.1.2⟩
  rintro ⟨ok,arc⟩
  obtain ⟨x,inside,eq⟩ := maximal_pose pos ord ok
  exact ⟨x,inside,fun i => (arc i).trans_eq (eq i).symm⟩

theorem radial_connected (pos : ∀ i, 0 < l i) (ord : l ≤ h) :
    IsPathConnected (screened d (Icc l h)) ↔
      (∀ i, l i + h i ≤ ∑ j, h j) ∧ ArcFloor d h := by
  rw [← radial_iff pos ord]
  refine ⟨fun h => h.nonempty,?_⟩
  rintro ⟨x,hx⟩
  exact ⟨x,hx,fun _ hy => (convex_motion (fun _ m i => (pos i).trans_le (m.1 i))
    (convex_Icc l h)).mpr ⟨hx,hy⟩⟩

assert_kernel_only fixed_far
assert_kernel_only radial_motion
assert_kernel_only convex_motion
assert_kernel_only maximal_pose
assert_kernel_only radial_iff
assert_kernel_only radial_connected
end
end TetraStereo.Combinatorics.Universal.Flip.Cone
