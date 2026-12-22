import TetraStereo.Engine.RingRotorSplitStorageFresh

/-! # Two true positions in one open cell admit common reports on arbitrary conull error sets -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {ι : Type*} [Fintype ι] {w a x : ℝ}

lemma witness {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [Measure.IsOpenPosMeasure μ] {U : Set X}
    (ho : IsOpen U) (hu : U.Nonempty) {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∃ x ∈ U, P x := by
  by_contra! hh
  exact ho.measure_ne_zero μ hu (measure_mono_null (fun x hx => hh x hx) (ae_iff.mp h))

theorem uniform_match {d : ℝ} (hd : |d| < 1) :
    Match unitLaw (fun x y => y = d+x) := by
  intro P Q hP hQ
  let I := Ioo (-(1/2):ℝ) (1/2)
  have hp : ∀ᵐ x ∂volume, x ∈ I → P x := (ae_restrict_iff' measurableSet_Ioo).mp hP
  have hq : ∀ᵐ x ∂volume, x ∈ I → Q x := (ae_restrict_iff' measurableSet_Ioo).mp hQ
  have hq' : ∀ᵐ x ∂volume, d+x ∈ I → Q (d+x) := by
    have hh : (volume : Measure ℝ).map (d + ·) = volume :=
      Measure.IsAddLeftInvariant.map_add_left_eq_self _
    rw [← hh] at hq
    exact ae_of_ae_map (p := fun x => x ∈ I → Q x) (by fun_prop) hq
  have ho : IsOpen (I ∩ (d+·) ⁻¹' I) :=
    isOpen_Ioo.inter (isOpen_Ioo.preimage (by fun_prop))
  have hm : -d/2 ∈ I ∩ (d+·) ⁻¹' I := by
    simp only [I,mem_inter_iff,mem_preimage,mem_Ioo]
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hd
    constructor <;> constructor <;> linarith
  obtain ⟨z,hz,h₁,h₂⟩ := witness volume ho ⟨_,hm⟩ (hp.and hq')
  exact ⟨z,d+z,h₁ hz.1,h₂ hz.2,rfl⟩

lemma nearest_of_inner {k : ℤ} (hw : 0 < w) (h : |x - lattice a w k| < w) :
    nearest a w x = lattice a w k := by
  unfold nearest
  apply congrArg
  rw [Int.floor_eq_iff]
  have hl : (k:ℝ)-1/2 < (x-a)/(2*w) := by
    rw [lt_div_iff₀ (by positivity)]
    unfold lattice at h
    linarith [(abs_lt.mp h).1]
  have hu : (x-a)/(2*w) < (k:ℝ)+1/2 := by
    rw [div_lt_iff₀ (by positivity)]
    unfold lattice at h
    linarith [(abs_lt.mp h).2]
  constructor <;> linarith

lemma diagonal {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {R : X → X → Prop} (h : ∀ x, R x x) : Match μ R := by
  intro P Q hP hQ
  obtain ⟨x,hx,hy⟩ := (hP.and hQ).exists
  exact ⟨x,x,hx,hy,h x⟩

variable (D : Device ι)

theorem noise_pair {n : ℕ} {p q r : ι → ℝ}
    (hp : p ∈ D.cell n r) (hq : q ∈ D.cell n r) (i : ι) :
    Match unitLaw (fun x y => D.reading n i (p i) x = D.reading n i (q i) y) := by
  unfold cell at hp hq
  by_cases h : D.radius n = 0
  · rw [if_pos h,mem_singleton_iff] at hp hq
    rw [hp,hq]
    exact diagonal _ (fun _ => rfl)
  have hw := lt_of_le_of_ne (D.nonneg n) (Ne.symm h)
  have hv : D.valid n r := by
    by_contra hn
    simp [h,hn] at hp
  rw [if_neg h,if_pos hv,Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hw] at hp hq
  have h₁ : |p i-r i| < D.radius n := by simpa using hp i
  have h₂ : |q i-r i| < D.radius n := by simpa using hq i
  by_cases hg : D.grid n = true
  · obtain ⟨k,hk⟩ := hv hg i
    rw [hk] at h₁ h₂
    apply diagonal
    intro z
    simp only [reading,if_neg h,if_pos hg,nearest_of_inner hw h₁,nearest_of_inner hw h₂]
  let d := (p i-q i)/(2*D.radius n)
  have hd : |d| < 1 := by
    unfold d
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*D.radius n),
      div_lt_iff₀ (by positivity),abs_lt]
    obtain ⟨ha,hb⟩ := abs_lt.mp h₁
    obtain ⟨hc,he⟩ := abs_lt.mp h₂
    constructor <;> linarith
  intro P Q hP hQ
  obtain ⟨x,y,hx,hy,rfl⟩ := uniform_match hd P Q hP hQ
  refine ⟨x,_,hx,hy,?_⟩
  simp only [reading,if_neg h,if_neg hg,d]
  field_simp
  ring

assert_kernel_only uniform_match
assert_kernel_only nearest_of_inner
assert_kernel_only noise_pair
end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
