import TetraStereo.Combinatorics.UniversalFlipFlat
import TetraStereo.Combinatorics.UniversalFlipLift
import TetraStereo.Combinatorics.UniversalFlipPlaneBox
import TetraStereo.Combinatorics.UniversalFlipSeven

/-!
# Exact path components for four points under distance constraints

Convexity is required only in squared-distance space. No convexity of
the Cartesian configuration space is assumed. In an independent box
we can detect a path between the two orientations using seven tests.
-/

namespace TetraStereo.Combinatorics.Universal.Flip
open UniversalStereo.Shape Set
open scoped unitInterval
noncomputable section

def Along (R : Set Pose) := ∀ p ∈ R, ∀ q ∈ R, ∀ t : I, ∀ r : Pose,
  lengths r = blend (lengths p) (lengths q) t → r ∈ R

theorem along_join {R : Set Pose} (conv : Along R) {p q : Pose} (hp : p ∈ R) (hq : q ∈ R)
    (same : 0 ≤ orient p * orient q) : JoinedIn R p q := by
  obtain ⟨γ,hγ⟩ := lift_segment p q same
  exact ⟨γ,fun t => conv p hp q hq t _ (funext fun i => funext (hγ t i))⟩

theorem joined_iff {R : Set Pose} (conv : Along R) {p q : Pose} (hp : p ∈ R) (hq : q ∈ R) :
    JoinedIn R p q ↔ 0 ≤ orient p * orient q ∨ ∃ r ∈ R, orient r = 0 := by
  constructor
  · intro motion
    exact or_iff_not_imp_left.mpr fun ne => must_flat motion (lt_of_not_ge ne)
  rintro (same|⟨r,hr,e⟩)
  · exact along_join conv hp hq same
  exact (along_join conv hp hr (by simp [e])).trans (along_join conv hr hq (by simp [e]))

theorem along_box (lo hi : Table) : Along (region lo hi) := by
  intro p hp q hq t r e
  change Box lo hi (lengths r)
  rw [e]
  exact blend_mem hp hq t.property

theorem seven_motion {lo hi : Six} {p q : Pose}
    (hp : p ∈ region lo.table hi.table) (hq : q ∈ region lo.table hi.table) :
    JoinedIn (region lo.table hi.table) p q ↔ 0 ≤ orient p * orient q ∨ locked lo hi = false := by
  have a : Box lo.table hi.table (lengths p) := hp
  have ord := fun i j => (a i j).1.trans (a i j).2
  rw [joined_iff (along_box _ _) hp hq,flat_iff_bad lo.clean hi.clean hp,
    ← Bool.not_eq_true,locked_iff lo hi ord,← cut_iff _ _ ord]
  push Not
  rfl

theorem along_ring (l L u U v W : ℝ) : Along {p | FlipPlane.Fits l L u U v W p} := by
  intro p hp q hq t r e
  have each (i j : Fin 4) {a b : ℝ} (x : ‖p i-p j‖^2 ∈ Icc a b)
      (y : ‖q i-q j‖^2 ∈ Icc a b) : ‖r i-r j‖^2 ∈ Icc a b := by
    change lengths r i j ∈ Icc a b
    rw [e]
    exact blend_mem (lo := fun _ _ : Unit => a) (hi := fun _ _ => b)
      (s := fun _ _ => lengths p i j) (u := fun _ _ => lengths q i j)
      (fun _ _ => x) (fun _ _ => y) t.property () ()
  obtain ⟨a,b,c,d,f,g⟩ := hp
  obtain ⟨a',b',c',d',f',g'⟩ := hq
  exact ⟨each _ _ a a',each _ _ b b',each _ _ c c',each _ _ d d',each _ _ f f',each _ _ g g'⟩

theorem ring_motion {p q : Pose} {l L u U v W : ℝ}
    (hp : FlipPlane.Fits l L u U v W p) (hq : FlipPlane.Fits l L u U v W q)
    (ac : L-l < u) (bd : L-l < v) :
    JoinedIn {r | FlipPlane.Fits l L u U v W r} p q ↔
      0 ≤ orient p * orient q ∨ 4*l ≤ U+W := by
  have upper := hp.upper
  obtain ⟨a,_,_,_,f,g⟩ := id (show FlipPlane.Fits l L u U v W p from hp)
  have hl := a.1.trans a.2
  have hu := f.1.trans f.2
  have hv := g.1.trans g.2
  have cap : u+v ≤ 4*L := (add_le_add f.1 g.1).trans upper
  rw [joined_iff (along_ring _ _ _ _ _ _) hp hq]
  exact or_congr_right <|
    (FlipPlane.planar_iff hl hu hv ac bd).trans (and_iff_left cap)

assert_kernel_only joined_iff
assert_kernel_only seven_motion
assert_kernel_only ring_motion

end
end TetraStereo.Combinatorics.Universal.Flip
