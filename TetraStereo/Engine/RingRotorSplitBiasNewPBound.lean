import TetraStereo.Engine.RingRotorSplitBiasNewPChain

/-! # A random one-half Hölder constant on each bounded rational interval -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Vary.RegularPath

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}

abbrev Points (n : ℕ) := {r : ℚ // |(r:ℝ)| < n}

def atPoint (n : ℕ) (x : Points n) := (x.val:ℝ)

def quotient (X : ℝ → Ω → ℝ) (s t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((X t ω-X s ω)^2/|t-s|)

def panel (X : ℝ → Ω → ℝ) (n : ℕ) (F : Finset (Points n)) (ω : Ω) :=
  ⨆ p ∈ F, ⨆ q ∈ F, quotient X (atPoint n p) (atPoint n q) ω

theorem Control.panel_meas (h : Control μ X) (n : ℕ) (F : Finset (Points n)) :
    Measurable (panel X n F) := by
  refine Measurable.iSup fun p => Measurable.iSup fun _ => Measurable.iSup fun q =>
    Measurable.iSup fun _ => ?_
  unfold quotient
  exact ((((h.meas _).sub (h.meas _)).pow_const _).div_const _).ennreal_ofReal

theorem Control.panel_bound (h : Control μ X) (n : ℕ) (F : Finset (Points n)) :
    (∫⁻ ω, panel X n F ω ∂μ) ≤ ENNReal.ofReal (n+(n:ℝ)) := by
  classical
  let G := F.image (atPoint n)
  have hg : ∀ r ∈ G, -(n:ℝ) < r ∧ r ≤ n := by
    intro r hr
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(abs_lt.mp p.2).1,(abs_lt.mp p.2).2.le⟩
  obtain ⟨E,hp,hi,hm,he⟩ := h.chain G (-(n:ℝ)) n (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hg
  rw [sub_neg_eq_add] at hm
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hm)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp)]
  refine lintegral_mono fun ω => iSup_le fun p => iSup_le fun hP =>
    iSup_le fun q => iSup_le fun hQ => ENNReal.ofReal_le_ofReal ?_
  have hs : atPoint n p ∈ insert (-(n:ℝ)) G :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hP)
  have ht : atPoint n q ∈ insert (-(n:ℝ)) G :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hQ)
  rcases lt_trichotomy (atPoint n p) (atPoint n q) with hlt | hEq | hgt
  · rw [abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)]
    exact he _ hs _ ht hlt.le ω
  · simp [hEq,hp]
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hgt),div_le_iff₀ (sub_pos.mpr hgt),
    sub_sq_comm]
  exact he _ ht _ hs hgt.le ω

omit [MeasurableSpace Ω] in
theorem directed_panel (X : ℝ → Ω → ℝ) (n : ℕ) : Directed (· ≤ ·) (panel X n) := by
  classical
  intro F G
  have h (A B : Finset (Points n)) (hAB : A ⊆ B) : panel X n A ≤ panel X n B :=
    fun ω => iSup_mono fun _ => iSup_mono' fun ha => ⟨hAB ha, iSup_mono fun _ =>
      iSup_mono' fun hb => ⟨hAB hb,le_rfl⟩⟩
  exact ⟨F ∪ G,h F _ Finset.subset_union_left,h G _ Finset.subset_union_right⟩

def good (X : ℝ → Ω → ℝ) : Set Ω :=
  {ω | ∀ n : ℕ, (⨆ F, panel X n F ω) < ∞}

theorem Control.good_meas (h : Control μ X) : MeasurableSet (good X) := by
  simp only [good,setOf_forall]
  exact MeasurableSet.iInter fun n => measurableSet_lt
    (Measurable.iSup (h.panel_meas n)) measurable_const

theorem Control.good_ae (h : Control μ X) : ∀ᵐ ω ∂μ, ω ∈ good X := by
  refine ae_all_iff.mpr fun n => ae_lt_top (Measurable.iSup (h.panel_meas n)) ?_
  rw [lintegral_iSup_directed_of_measurable (h.panel_meas n) (directed_panel X n)]
  exact ne_of_lt ((iSup_le (h.panel_bound n)).trans_lt ENNReal.ofReal_lt_top)

assert_kernel_only Control.good_meas
assert_kernel_only Control.good_ae
end TetraStereo.Engine.RingSaddle.Vary.RegularPath
