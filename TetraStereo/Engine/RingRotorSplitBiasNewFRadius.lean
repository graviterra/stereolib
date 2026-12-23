import TetraStereo.Engine.RingRotorSplitBiasNewFUpper

/-! # The unique positive solution to the information equation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

open scoped Classical
def radiusN (s b : ι → ℝ) :=
  if h : ∃ r, 0 < r ∧ P.energy s b r = 1 then Classical.choose h else 1

theorem energy_zero (s b : ι → ℝ) : P.energy s b 0 = 0 := by simp [energy,cost]

theorem rate_spec {s b : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (he : 1 ≤ P.energy s b 1) :
    0 < P.radiusN s b ∧ P.energy s b (P.radiusN s b) = 1 := by
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1)
    (P.energy_continuous hs b).continuousOn
    (show 1 ∈ Icc (P.energy s b 0) (P.energy s b 1) by rw [P.energy_zero]; exact ⟨zero_le_one,he⟩)
  have h₀ : 0 < x := hx.1.lt_of_ne (by intro hz; rw [← hz,P.energy_zero] at h; exact zero_ne_one h)
  have hp : ∃ r, 0 < r ∧ P.energy s b r = 1 := ⟨x,h₀,h⟩
  rw [radiusN,dif_pos hp]
  exact hp.choose_spec

theorem root_le {s b : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    {x y : ℝ} (_hx : 0 < x) (hy : 0 < y)
    (he : P.energy s b x = 1) (hf : 1 ≤ P.energy s b y) : x ≤ y := by
  by_contra! h
  have hd : 1 < x/y := (one_lt_div hy).mpr h
  have hm := P.energy_grow hs b hd.le y
  rw [div_mul_cancel₀ _ hy.ne',he] at hm
  have hu := Real.rpow_lt_rpow zero_le_one hd P.small
  rw [Real.one_rpow] at hu
  exact (not_lt_of_ge hm) (one_lt_mul_of_lt_of_le hu hf)

theorem rate_unique {s b : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (he : 1 ≤ P.energy s b 1) :
    ∀ r, (0 < r ∧ P.energy s b r = 1) ↔ r = P.radiusN s b := by
  obtain ⟨h₀,h⟩ := P.rate_spec hs he
  intro r
  constructor
  · rintro ⟨hr,hr'⟩
    exact le_antisymm (P.root_le hs hr h₀ hr' h.ge) (P.root_le hs h₀ hr h hr'.ge)
  · rintro rfl
    exact ⟨h₀,h⟩

theorem rate_pure {b : ι → ℝ} (he : 1 ≤ P.energy 0 b 1) :
    P.radiusN 0 b = (∑ i, |b i|^P.κ)^(-(1/P.κ)) := by
  have h (x) : P.energy 0 b x = (∑ i, |b i|^P.κ) * |x|^P.κ := by
    simp only [energy,Pi.zero_apply,P.cost_pure,abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _),Finset.sum_mul]
  rw [h,abs_one,Real.one_rpow,mul_one] at he
  have hp := one_pos.trans_le he
  apply Eq.symm
  have h₀ : 1 ≤ P.energy 0 b 1 := by simpa [h] using he
  apply (P.rate_unique (s := 0) (fun _ => le_rfl) h₀ _).mp
  refine ⟨by positivity,?_⟩
  rw [h,abs_of_pos (by positivity),one_div,Real.rpow_neg hp.le,
    Real.inv_rpow (by positivity),Real.rpow_inv_rpow hp.le P.small.ne',mul_inv_cancel₀ hp.ne']

assert_kernel_only rate_spec
assert_kernel_only rate_unique
assert_kernel_only rate_pure
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
