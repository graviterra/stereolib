import TetraStereo.Combinatorics.UniversalFlipPlane

/-!
# Exact planar feasibility for an edge band and two diagonal bands

Take one common interval of squared edge lengths and independent
intervals for the two squared diagonals. If each diagonal lower bound
exceeds the edge spread, a planar witness exists exactly when the
sum interval for the diagonals meets four times the edge interval.
A centred rhombus suffices whenever a witness exists.
-/

namespace TetraStereo.Combinatorics.Universal.FlipPlane

open HexagonStrip Set
open scoped InnerProductSpace

abbrev Pose := Fin 4 → V

def Fits (l L u U v Vmax : ℝ) (p : Pose) :=
  ‖p 0 - p 1‖^2 ∈ Icc l L ∧ ‖p 1 - p 2‖^2 ∈ Icc l L ∧
  ‖p 2 - p 3‖^2 ∈ Icc l L ∧ ‖p 3 - p 0‖^2 ∈ Icc l L ∧
  ‖p 0 - p 2‖^2 ∈ Icc u U ∧ ‖p 1 - p 3‖^2 ∈ Icc v Vmax

noncomputable def volume (p : Pose) := det (p 1 - p 0) (p 2 - p 0) (p 3 - p 0)

theorem normXYZ (x : V) : ‖x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_succ]
  ring

variable {l L u U v Vmax x y : ℝ} {p : Pose}

theorem Fits.upper (f : Fits l L u U v Vmax p) :
    ‖p 0-p 2‖^2 + ‖p 1-p 3‖^2 ≤ 4*L := by
  obtain ⟨a,b,c,d,_⟩ := f
  linarith only [a.2,b.2,c.2,d.2,diagonal_sum (p 0) (p 1) (p 2) (p 3),
    sq_nonneg ‖p 0+p 2-(p 1+p 3)‖]

theorem Fits.lower (f : Fits l L u U v Vmax p)
    (ac : L-l < u) (bd : L-l < v) (flat : volume p = 0) :
    4*l ≤ ‖p 0-p 2‖^2 + ‖p 1-p 3‖^2 := by
  obtain ⟨a,b,c,d,e,g⟩ := f
  exact band flat (ac.trans_le e.1) (bd.trans_le g.1) a b c d

noncomputable def rhombus (x y : ℝ) : Pose :=
  let s := Real.sqrt x / 2
  let t := Real.sqrt y / 2
  ![!₂[s,0,0],!₂[0,t,0],!₂[-s,0,0],!₂[0,-t,0]]

theorem rhombus_flat (x y : ℝ) : volume (rhombus x y) = 0 := by
  simp [volume,rhombus,det]

theorem rhombus_fits (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Fits ((x+y)/4) ((x+y)/4) x x y y (rhombus x y) := by
  simp only [Fits,Icc_self,mem_singleton_iff,normXYZ]
  simp [rhombus]
  all_goals
    repeat' apply And.intro
    all_goals linarith only [Real.sq_sqrt hx,Real.sq_sqrt hy]

theorem Fits.mono {l' L' u' U' v' Vmax' : ℝ} (f : Fits l L u U v Vmax p)
    (edges : Icc l L ⊆ Icc l' L') (first : Icc u U ⊆ Icc u' U')
    (second : Icc v Vmax ⊆ Icc v' Vmax') : Fits l' L' u' U' v' Vmax' p := by
  obtain ⟨a,b,c,d,e,g⟩ := f
  exact ⟨edges a,edges b,edges c,edges d,first e,second g⟩

theorem planar_iff (hl : l ≤ L) (hu : u ≤ U) (hv : v ≤ Vmax)
    (ac : L-l < u) (bd : L-l < v) :
    (∃ p, Fits l L u U v Vmax p ∧ volume p = 0) ↔
      4*l ≤ U+Vmax ∧ u+v ≤ 4*L := by
  constructor
  · rintro ⟨p,f,h⟩
    have low := f.lower ac bd h
    have high := f.upper
    obtain ⟨_,_,_,_,e,g⟩ := f
    constructor <;> linarith only [low,high,e.1,e.2,g.1,g.2]
  rintro ⟨h₁,h₂⟩
  let T := max (4*l) (u+v)
  have hT : 4*l ≤ T := le_max_left _ _
  have hT' : u+v ≤ T := le_max_right _ _
  have hT₁ : T ≤ U+Vmax := max_le h₁ (add_le_add hu hv)
  have hT₂ : T ≤ 4*L := max_le (by linarith only [hl]) h₂
  let x := max u (T-Vmax)
  let y := T-x
  have hx : u ≤ x := le_max_left _ _
  have hx' : T-Vmax ≤ x := le_max_right _ _
  have hxU : x ≤ U := max_le hu (by linarith only [hT₁])
  have hxv : x ≤ T-v := max_le (by linarith only [hT']) (by linarith only [hv])
  have hy : v ≤ y := by unfold y; linarith only [hxv]
  have hyV : y ≤ Vmax := by unfold y; linarith only [hx']
  refine ⟨rhombus x y,?_,rhombus_flat x y⟩
  apply (rhombus_fits (show 0 ≤ x by linarith only [ac,hx,hl])
    (show 0 ≤ y by linarith only [bd,hy,hl])).mono
  · apply Icc_subset_Icc <;> unfold y <;> linarith only [hT,hT₂]
  · exact Icc_subset_Icc hx hxU
  exact Icc_subset_Icc hy hyV

assert_kernel_only Fits.upper
assert_kernel_only Fits.lower
assert_kernel_only rhombus_flat
assert_kernel_only rhombus_fits
assert_kernel_only planar_iff

end TetraStereo.Combinatorics.Universal.FlipPlane
