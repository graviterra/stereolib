import TetraStereo.Combinatorics.UniversalFlipPlanePucker

/-!
# Sharp edge and diagonal tradeoff in a puckered four-cycle

The starting and finishing squares both have edge squares 117/50
and diagonal squares 9/2. The signed volumes have opposite signs.
Allow the edge squares to fall as low as l and the diagonal squares
to grow as high as M. The sharp minimum M is max(9/2,2l).
No symmetry of a competing path is assumed, and the attaining path
keeps the four closed edges embedded throughout.
-/

namespace TetraStereo.Combinatorics.Universal.FlipPlane

open HexagonStrip Set
open scoped unitInterval

noncomputable section

def allowed (l M : ℝ) := {p | Fits l (117/50) (9/2) M (9/2) M p}

theorem flat_on_path (γ : Path start finish) : ∃ t, volume (γ t) = 0 := by
  have a : finish ∈ range γ := ⟨1,γ.target⟩
  have b : start ∈ range γ := ⟨0,γ.source⟩
  have h : (0:ℝ) ∈ Icc (volume finish) (volume start) := by
    norm_num [end_volumes.1,end_volumes.2]
  obtain ⟨_,⟨t,rfl⟩,e⟩ := (isPreconnected_range γ.continuous).intermediate_value a b
    continuous_volume.continuousOn h
  exact ⟨t,e⟩

theorem necessary {l M : ℝ} (h : JoinedIn (allowed l M) start finish) :
    l ≤ 117/50 ∧ max (9/2) (2*l) ≤ M := by
  obtain ⟨e,_,_,_,g,_⟩ := h.source_mem
  have low := e.1.trans e.2
  have bound := g.1.trans g.2
  refine ⟨low,max_le bound ?_⟩
  by_cases small : 2*l ≤ 9/2
  · exact small.trans bound
  have big : 117/50-l < 9/2 := by linarith only [small]
  obtain ⟨γ,hγ⟩ := h
  obtain ⟨t,ht⟩ := flat_on_path γ
  have f : Fits l (117/50) (9/2) M (9/2) M (γ t) := hγ t
  have atPlane := f.lower big big ht
  obtain ⟨_,_,_,_,u,v⟩ := f
  linarith only [atPlane,u.2,v.2]

def height (t : I) : ℝ := (3/20)*(2*(t:ℝ)-1)
def width (l c : ℝ) : ℝ := Real.sqrt (max (9/16) (l/4-c^2))

theorem height_sq (t : I) : height t ^ 2 ≤ 9/400 := by
  have a : -(3/20) ≤ height t := by unfold height; linarith [t.property.1]
  have b : height t ≤ 3/20 := by unfold height; linarith [t.property.2]
  nlinarith

theorem width_pos (l c : ℝ) : 0 < width l c := by
  unfold width
  apply Real.sqrt_pos.mpr
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 9/16) (le_max_left _ _)

private theorem end_width {l c : ℝ} (hl : l ≤ 117/50) (hc : c^2 = 9/400) :
    width l c = 3/4 := by
  rw [width,max_eq_left (show l/4-c^2 ≤ 9/16 by linarith only [hl,hc]),
    Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num

def trajectory (l : ℝ) (hl : l ≤ 117/50) : Path start finish where
  toFun t := pucker (width l (height t)) (height t)
  continuous_toFun := by
    apply continuous_pucker
    · unfold width height
      fun_prop
    unfold height
    fun_prop
  source' := by
    rw [end_width hl (by norm_num [height]),show height 0 = -3/20 by norm_num [height]]
    rfl
  target' := by
    rw [end_width hl (by norm_num [height]),show height 1 = 3/20 by norm_num [height]]
    rfl

theorem trajectory_spec {l M : ℝ} (hl : l ≤ 117/50) (hm : max (9/2) (2*l) ≤ M) (t : I) :
    trajectory l hl t ∈ allowed l M ∧ Embedded (trajectory l hl t) := by
  let c := height t
  let h := width l c
  have e : h^2 = max (9/16) (l/4-c^2) := Real.sq_sqrt
    (le_trans (by norm_num : (0:ℝ) ≤ 9/16) (le_max_left _ _))
  have hc : c^2 ≤ 9/400 := height_sq t
  have lo : 9/16 ≤ h^2 := e.symm ▸ le_max_left _ _
  have hi : l/4-c^2 ≤ h^2 := e.symm ▸ le_max_right _ _
  have edge : 4*(h^2+c^2) ≤ 117/50 := by
    rw [e]
    rcases le_total (9/16) (l/4-c^2) with a|a
    · rw [max_eq_right a]
      linarith only [hl]
    rw [max_eq_left a]
    linarith only [hc]
  have dg : Icc (8*h^2) (8*h^2) ⊆ Icc (9/2) M := by
    apply Icc_subset_Icc
    · linarith only [lo]
    obtain ⟨u,v⟩ := max_le_iff.mp hm
    rw [e]
    rcases le_total (9/16) (l/4-c^2) with a|a
    · rw [max_eq_right a]
      linarith only [v,sq_nonneg c]
    rw [max_eq_left a]
    linarith only [u]
  exact ⟨(dimensions h c).mono (Icc_subset_Icc (by linarith only [hi]) edge) dg dg,
    pucker_embedded (width_pos l c) c⟩

theorem embedded_iff (l M : ℝ) :
    JoinedIn {p | p ∈ allowed l M ∧ Embedded p} start finish ↔
      l ≤ 117/50 ∧ max (9/2) (2*l) ≤ M := by
  constructor
  · exact fun h => necessary (h.mono (fun _ hp => hp.1))
  rintro ⟨hl,hm⟩
  exact ⟨trajectory l hl,trajectory_spec hl hm⟩

theorem tradeoff (l M : ℝ) :
    JoinedIn (allowed l M) start finish ↔ l ≤ 117/50 ∧ max (9/2) (2*l) ≤ M :=
  ⟨necessary,fun h => ((embedded_iff l M).mpr h).mono (fun _ h => h.1)⟩

theorem fixed_edges (M : ℝ) :
    JoinedIn {p | p ∈ allowed (117/50) M ∧ Embedded p} start finish ↔ 117/25 ≤ M := by
  rw [embedded_iff,max_eq_right (by norm_num : (9:ℝ)/2 ≤ 2*(117/50))]
  norm_num

end

def test (l M : ℚ) : Bool := decide (l ≤ 117/50 ∧ max (9/2) (2*l) ≤ M)

theorem test_iff (l M : ℚ) :
    test l M = true ↔ JoinedIn {p | p ∈ allowed l M ∧ Embedded p} start finish := by
  rw [test,decide_eq_true_eq,embedded_iff,max_le_iff,max_le_iff]
  rw [← show ((117/50 : ℚ):ℝ) = 117/50 by norm_num,
      ← show ((9/2 : ℚ):ℝ) = 9/2 by norm_num]
  norm_cast

assert_kernel_only flat_on_path
assert_kernel_only necessary
assert_kernel_only trajectory_spec
assert_kernel_only embedded_iff
assert_kernel_only tradeoff
assert_kernel_only fixed_edges
assert_kernel_only test_iff

#guard test (117/50) (117/25)
#guard !test (117/50) (46799/10000)
#guard test (23/10) (23/5)
#guard !test (23/10) (45999/10000)
#guard test (9/4) (9/2)
#guard !test (9/4) (44999/10000)

end TetraStereo.Combinatorics.Universal.FlipPlane
