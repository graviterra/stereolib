import TetraStereo.Combinatorics.UniversalFlipPlaneEmbedded
import TetraStereo.Combinatorics.UniversalFlipRuntime

/-!
# A scale-free tradeoff and an illustrative cyclobutane skeleton

At a puckered square with horizontal half-width h and vertical
half-height c, the opposite squared distances start at 8h². Edges
may shorten down to squared length l. The least common squared
diagonal ceiling is max (8h²) (2l).

The numerical example uses the NIST CCCBDB entry for cyclobutane
(287230, neutral), specifically the tabulated C–C distance 1.555 Å.
The rational 16–63–65 triangle is a modelling choice. Hydrogen
positions, electronic energy and rate constants are outside this model.
-/
namespace TetraStereo.Combinatorics.Universal.Flip.Scale

open FlipPlane Set
noncomputable section

def window (h c l D : ℝ) : Set Flip.Pose :=
  {p | Fits l (4*(h^2+c^2)) (8*h^2) D (8*h^2) D p ∧ Embedded p}

private theorem ends {h c l D : ℝ} (hl : l ≤ 4*(h^2+c^2)) (hd : 8*h^2 ≤ D) :
    Fits l (4*(h^2+c^2)) (8*h^2) D (8*h^2) D (pucker h c) ∧
    Fits l (4*(h^2+c^2)) (8*h^2) D (8*h^2) D (pucker h (-c)) := by
  have a := Icc_subset_Icc hl (le_refl (4*(h^2+c^2)))
  have b := Icc_subset_Icc (le_refl (8*h^2)) hd
  have n := dimensions h (-c)
  rw [neg_sq] at n
  exact ⟨(dimensions h c).mono a b b,n.mono a b b⟩

theorem trade {h c : ℝ} (hc : 0 < c) (thin : c ≤ h) (l D : ℝ) :
    JoinedIn (window h c l D) (pucker h c) (pucker h (-c)) ↔
      l ≤ 4*(h^2+c^2) ∧ max (8*h^2) (2*l) ≤ D := by
  have hh := hc.trans_le thin
  have signs : orient (pucker h c) * orient (pucker h (-c)) < 0 := by
    change FlipPlane.volume (pucker h c) * FlipPlane.volume (pucker h (-c)) < 0
    rw [pucker_volume,pucker_volume]
    have a : 0 < 16*h^2*c := by positivity
    have b : -16*h^2*c < 0 := by linarith only [a]
    exact mul_neg_of_neg_of_pos b (by linarith only [a])
  have safe : 4*(h^2+c^2) - 4*h^2 < 8*h^2 := by nlinarith
  constructor
  · intro m
    have f := m.source_mem.1
    have e := (dimensions h c)
    have hl := f.1.1.trans e.1.2
    have hd := e.2.2.2.2.1.1.trans f.2.2.2.2.1.2
    refine ⟨hl,max_le hd ?_⟩
    by_cases small : l ≤ 4*h^2
    · linarith only [small,hd]
    have a : 4*(h^2+c^2) - l < 8*h^2 := by linarith only [small,safe]
    have b := ((ring_motion_embedded f m.target_mem.1 a a).mp m).resolve_left (not_le.mpr signs)
    linarith only [b]
  rintro ⟨hl,hD⟩
  have hd := (max_le_iff.mp hD).1
  let k := max l (4*h^2)
  have b : k ≤ 4*(h^2+c^2) := max_le hl (by nlinarith [sq_nonneg c])
  have a : 4*(h^2+c^2) - k < 8*h^2 := by linarith only [safe,le_max_right l (4*h^2)]
  have m : 4*k ≤ D+D := by
    unfold k
    rcases max_choice l (4*h^2) with s|s <;> rw [s] <;>
      linarith only [hd,(max_le_iff.mp hD).2]
  obtain ⟨x,y⟩ := ends b hd
  exact ((ring_motion_embedded x y a a).mpr (Or.inr m)).mono fun _ hp =>
    ⟨hp.1.mono (Icc_subset_Icc (le_max_left _ _) le_rfl) Subset.rfl Subset.rfl,hp.2⟩

def edge : ℝ := 311/200
def half : ℝ := edge*63/130
def rise : ℝ := edge*8/65

theorem calibration : 4*(half^2+rise^2) = edge^2 ∧ 2*rise/edge = 16/65 ∧
    8*half^2 = 2*edge^2*(63/65)^2 := by
  norm_num [edge,half,rise]

theorem fixed_bond (D : ℝ) :
    JoinedIn (window half rise (edge^2) D) (pucker half rise) (pucker half (-rise)) ↔
      96721/20000 ≤ D := by
  rw [trade (by norm_num [rise,edge]) (by norm_num [half,rise,edge])]
  norm_num [half,rise,edge]

theorem fixed_diagonal (l : ℝ) :
    JoinedIn (window half rise l (8*half^2)) (pucker half rise) (pucker half (-rise)) ↔
      l ≤ (edge*63/65)^2 := by
  rw [trade (by norm_num [rise,edge]) (by norm_num [half,rise,edge]),max_le_iff]
  norm_num [half,rise,edge]
  constructor
  · rintro ⟨_,h⟩
    linarith only [h]
  intro h
  constructor <;> linarith only [h]

assert_kernel_only trade
assert_kernel_only calibration
assert_kernel_only fixed_bond
assert_kernel_only fixed_diagonal

end

private def coords (z : ℚ) : QPose :=
  let x : ℚ := (311/200)*63/130
  ![![x,x,z],![-x,x,-z],![-x,-x,z],![x,-x,-z]]

private def ring (d : ℚ) : Six :=
  let e : ℚ := (311/200)^2
  ⟨e,d,e,e,d,e⟩

theorem exact_replay :
    let p := coords (311/1625)
    let q := coords (-(311/1625))
    let lo := ring (2*(311/200)^2*(63/65)^2)
    (motionM lo (ring (96721/20000)) p q).out = some true ∧
    (motionM lo (ring (96720/20000)) p q).out = some false := by
  decide +kernel

assert_kernel_only exact_replay
end TetraStereo.Combinatorics.Universal.Flip.Scale
