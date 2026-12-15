import TetraStereo.Combinatorics.UniversalOrbitTensorReject

/-!
# Half-open windows require continuum many rectangles for each answer

An included endpoint supplies the accepted diagonal and an excluded
endpoint supplies the rejected one. Near the lower limit the crossed
corners exchange roles relative to the upper limit.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
open Set Cardinal Filter
open scoped Topology

def HalfOpen (lo hi : ℚ) (includeLeft : Bool) (i : Input) (v : ℝ) :=
  v ∈ Ioo (-1:ℝ) 0 ∧ sep i.val v ∈
    (if includeLeft then Ico (lo:ℝ) hi else Ioc (lo:ℝ) hi)

private theorem diagonal {S : Input → ℝ → Prop} {δ : ℝ} (pos : 0 < δ)
    (x : Ioo (0:ℝ) δ → Input) (y : Ioo (0:ℝ) δ → ℝ)
    (yes : ∀ i, S (x i) (y i))
    (no : ∀ i j, i < j → S (x i) (y j) → S (x j) (y i) → False) :
    Minimum S 𝔠 := by
  constructor
  · exact ⟨Input,fun i => {i},fun i => {v | S i v},interval_card,fun i v => by simp⟩
  intro T A B good
  choose t a b using fun i => (good _ _).mpr (yes i)
  have diff (i j) (lt : i < j) (e : t i = t j) : False :=
    no i j lt ((good _ _).mp ⟨t i,a i,e.symm ▸ b j⟩) ((good _ _).mp ⟨t j,a j,e ▸ b i⟩)
  rw [← mk_Ioo_real pos]
  apply mk_le_of_injective (f := t)
  intro i j e
  exact le_antisymm (le_of_not_gt fun gt => diff j i gt e.symm)
    (le_of_not_gt fun lt => diff i j lt e)

variable {lo hi : ℚ}

private theorem lower_corners (lower : 1 ≤ lo) (gap : lo < hi) (upper : hi < 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (x : Ioo (0:ℝ) δ → Input) (y : Ioo (0:ℝ) δ → ℝ),
      (∀ j, y j ∈ Ioo (-1:ℝ) 0 ∧ sep (x j).val (y j) = lo) ∧
      ∀ i j, i < j → sep (x i).val (y j) < lo ∧ Strict lo hi (x j) (y i) := by
  have g : (lo:ℝ) < hi := by exact_mod_cast gap
  have h : (hi:ℝ) < 2 := by exact_mod_cast upper
  have l : 1 ≤ (lo:ℝ) := by exact_mod_cast lower
  obtain ⟨w,hw,rw'⟩ := root l (g.trans h) (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) (1/2))
  have p : residual hi 0 w < 0 := lt_of_not_ge fun e =>
    (lt_of_eq_of_lt ((exact_sep ..).mp rw') g).not_ge ((signs ..).2.mp e)
  have c : Continuous (fun u => residual hi u w) := by unfold residual; fun_prop
  obtain ⟨d,hd,near⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((c.continuousAt.eventually (gt_mem_nhds p)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  let J := ↥(Ioo (0:ℝ) (min d (1/2)))
  let x : J → Input := fun i => ⟨i.val,i.property.1.le,i.property.2.le.trans (min_le_right _ _)⟩
  choose y hy r using fun i : J => root l (g.trans h) (x i).property
  have above (i : J) : w < y i := by
    have s := rw'.symm.trans_lt (increasing (g.trans h) le_rfl i.property.1 hw.2)
    rcases lt_trichotomy w (y i) with lt|e|gt
    · exact lt
    · rw [e] at s
      exact (s.ne' (r i)).elim
    exact ((s.trans (decreasing (g.trans h) i.property.1.le gt hw.2)).ne' (r i)).elim
  refine ⟨_,lt_min hd (by norm_num),x,y,fun j => ⟨hy j,(exact_sep ..).mp (r j)⟩,?_⟩
  intro i j lt
  have rise (z : J) : residual lo (x i).val (y z) < residual lo (x j).val (y z) :=
    increasing (g.trans h) i.property.1.le lt (hy z).2
  have bound : residual hi (x j).val w < 0 :=
    near ⟨j.property.1,j.property.2.trans_le (min_le_left _ _)⟩
  have high := (decreasing h (x j).property.1 (above i) (hy i).2).trans bound
  exact ⟨lt_of_not_ge fun e => ((rise j).trans_eq (r j)).not_ge ((signs ..).2.mpr e),
    hy i,lt_of_not_ge fun e => ((r i).symm.trans_lt (rise i)).not_ge ((signs ..).1.mpr e),
    lt_of_not_ge fun e => high.not_ge ((signs ..).2.mpr e)⟩

theorem half_open (lower : 1 ≤ lo) (gap : lo < hi) (upper : hi < 2) (includeLeft : Bool) :
    Minimum (HalfOpen lo hi includeLeft) 𝔠 ∧ Minimum (Reject (HalfOpen lo hi includeLeft)) 𝔠 := by
  have h : Window lo hi := ⟨gap.le,lower.trans gap.le,upper⟩
  have g : (lo:ℝ) < hi := by exact_mod_cast gap
  obtain ⟨δ,d,x,y,top,cross⟩ := h.crossed_corners gap
  obtain ⟨ε,e,a,b,bot,reverse⟩ := lower_corners lower gap upper
  have gate (j : Ioo (0:ℝ) δ) : y j ∈ Ioo (-1:ℝ) 0 := by
    obtain ⟨t,ht,lt⟩ := exists_between j.property.1
    exact (cross ⟨t,ht,lt.trans j.property.2⟩ j lt).1.1
  cases includeLeft
  · refine ⟨diagonal d x y ?_ ?_,diagonal e a b ?_ ?_⟩
    · exact fun i => ⟨gate i,g.trans_eq (top i).symm,(top i).le⟩
    · exact fun i j lt _ yes => (cross i j lt).2.not_ge yes.2.2
    · exact fun i yes => yes.2.1.ne (bot i).2.symm
    intro i j lt _ no
    obtain ⟨v,l,u⟩ := (reverse i j lt).2
    exact no ⟨v,l,u.le⟩
  refine ⟨diagonal e a b ?_ ?_,diagonal d x y ?_ ?_⟩
  · exact fun i => ⟨(bot i).1,(bot i).2.ge,(bot i).2.trans_lt g⟩
  · exact fun i j lt yes _ => (reverse i j lt).1.not_ge yes.2.1
  · exact fun i yes => yes.2.2.ne (top i)
  intro i j lt no _
  obtain ⟨v,l,u⟩ := (cross i j lt).1
  exact no ⟨v,l.le,u⟩

assert_kernel_only half_open
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
