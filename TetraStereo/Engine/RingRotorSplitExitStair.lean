import TetraStereo.Engine.RingRotorSplitExitMixture

/-!
# The diagonal gain event from ordinary joint survival limits

Partition the first coordinate in strips. On each strip the diagonal
threshold lies between two deterministic horizontal cuts. The probability
between those cuts is estimated without assuming a joint density.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {U V : Ω → ℝ} {c t : ℝ} {n : ℕ}

def rect (μ : Measure Ω) (U V : Ω → ℝ) (x y : ℝ) :=
  μ.real {ω | x < U ω ∧ y < V ω}

def cut (c t u : ℝ) := (u+t*(c-1))/c

def grid (n i : ℕ) := (i:ℝ)/n

def stair (P : ℝ → ℝ → ℝ) (c t : ℝ) (n j : ℕ) :=
  ∑ i ∈ Finset.range n,
    (P (grid n i) (cut c t (grid n (i+j))) -
      P (grid n (i+1)) (cut c t (grid n (i+j))))

def tailGain (μ : Measure Ω) (U V : Ω → ℝ) (c t : ℝ) :=
  μ.real {ω | t < (c*V ω-U ω)/(c-1)}

theorem cut_iff (hc : 1 < c) (u w t : ℝ) :
    t < (c*w-u)/(c-1) ↔ cut c t u < w := by
  unfold cut
  rw [lt_div_iff₀ (by linarith : 0 < c-1),div_lt_iff₀ (by linarith : 0 < c)]
  constructor <;> intro h <;> linarith

theorem grid_mem (hn : 0 < n) {i : ℕ} (hi : i ≤ n) : grid n i ∈ Icc (0:ℝ) 1 := by
  unfold grid
  exact ⟨by positivity, (div_le_one (by positivity : 0 < (n:ℝ))).mpr (by exact_mod_cast hi)⟩

theorem cut_mem (hc : 1 < c) (ht : t ∈ Ioo (0:ℝ) 1) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) : cut c t u ∈ Icc (0:ℝ) 1 := by
  have hp := zero_lt_one.trans hc
  have hd : 0 < c-1 := by linarith
  unfold cut
  exact ⟨div_nonneg (add_nonneg hu.1 (mul_nonneg ht.1.le hd.le)) hp.le,
    (div_le_one hp).mpr (by nlinarith [ht.2,hu.2])⟩

theorem rect_diff (hU : Measurable U) (hV : Measurable V) {a b : ℝ}
    (hab : a ≤ b) (z : ℝ) :
    rect μ U V a z - rect μ U V b z = μ.real {ω | a < U ω ∧ U ω ≤ b ∧ z < V ω} := by
  unfold rect
  have hsub : {ω | b < U ω ∧ z < V ω} ⊆ {ω | a < U ω ∧ z < V ω} :=
    fun _ h => ⟨hab.trans_lt h.1,h.2⟩
  rw [← measureReal_diff hsub ((measurableSet_lt measurable_const hU).inter
    (measurableSet_lt measurable_const hV))]
  congr 1
  ext ω
  simp only [mem_diff,mem_setOf_eq]
  grind

theorem stair_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (hU : Measurable U)
    (hV : Measurable V) (hc : 1 < c) (hn : 0 < n) (t : ℝ) :
    stair (rect μ U V) c t n 1 ≤ tailGain μ U V c t ∧
    tailGain μ U V c t ≤ stair (rect μ U V) c t n 0 +
      (1 - (rect μ U V 0 0 - rect μ U V 1 0)) := by
  let A := {ω | t < (c*V ω-U ω)/(c-1)}
  have ha : MeasurableSet A := by unfold A; exact measurableSet_lt measurable_const (by fun_prop)
  let F := fun i => μ.real {ω | grid n i < U ω ∧ ω ∈ A}
  let B := {ω | 0 < U ω ∧ U ω ≤ 1 ∧ ω ∈ A}
  have hd (i : ℕ) : grid n i ≤ grid n (i+1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by positivity)
  have hd' (i : ℕ) : F i - F (i+1) =
      μ.real {ω | grid n i < U ω ∧ U ω ≤ grid n (i+1) ∧ ω ∈ A} := by
    have hh : {ω | grid n (i+1) < U ω ∧ ω ∈ A} ⊆ {ω | grid n i < U ω ∧ ω ∈ A} :=
      fun _ h => ⟨(hd i).trans_lt h.1,h.2⟩
    unfold F
    rw [← measureReal_diff hh ((measurableSet_lt measurable_const hU).inter ha)]
    congr 1
    ext ω
    simp only [mem_diff,mem_setOf_eq]
    grind
  have hsum : (∑ i ∈ Finset.range n, (F i - F (i+1))) = μ.real B := by
    rw [Finset.sum_range_sub',show F 0 = μ.real {ω | 0 < U ω ∧ ω ∈ A} by simp [F,grid],
      show F n = μ.real {ω | 1 < U ω ∧ ω ∈ A} by simp [F,grid,hn.ne']]
    have hh : {ω | 1 < U ω ∧ ω ∈ A} ⊆ {ω | 0 < U ω ∧ ω ∈ A} :=
      fun _ h => ⟨zero_lt_one.trans h.1,h.2⟩
    rw [← measureReal_diff hh ((measurableSet_lt measurable_const hU).inter ha)]
    congr 1
    ext ω
    simp only [B,mem_diff,mem_setOf_eq]
    grind
  have hp := zero_lt_one.trans hc
  constructor
  · refine le_trans ?_ (measureReal_mono (show B ⊆ A from fun _ hw => hw.2.2))
    rw [← hsum]
    apply Finset.sum_le_sum
    intro i _
    rw [hd',rect_diff hU hV (hd i)]
    refine measureReal_mono ?_
    intro ω hw
    refine ⟨hw.1,hw.2.1,(cut_iff hc _ _ _).mpr ?_⟩
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (add_le_add hw.2.1 le_rfl) hp.le) hw.2.2
  · let C := {ω | 0 < U ω ∧ U ω ≤ 1 ∧ 0 < V ω}
    have hC : MeasurableSet C := (measurableSet_lt measurable_const hU).inter
      ((measurableSet_le hU measurable_const).inter (measurableSet_lt measurable_const hV))
    have hsub : A ⊆ B ∪ Cᶜ := by
      intro ω hw
      by_cases h : ω ∈ C
      · exact Or.inl ⟨h.1,h.2.1,hw⟩
      · exact Or.inr h
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    rw [measureReal_compl hC,probReal_univ,rect_diff hU hV zero_le_one,← hsum]
    apply add_le_add_left
    apply Finset.sum_le_sum
    intro i _
    rw [hd',rect_diff hU hV (hd i),Nat.add_zero]
    refine measureReal_mono ?_
    intro ω hw
    refine ⟨hw.1,hw.2.1,?_⟩
    have hu := (cut_iff hc (U ω) (V ω) t).mp hw.2.2
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (add_le_add hw.1.le le_rfl) hp.le) hu

assert_kernel_only stair_bound
end TetraStereo.Engine.RingSaddle.SplitExit
