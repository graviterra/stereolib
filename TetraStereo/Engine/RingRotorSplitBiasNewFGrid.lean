import TetraStereo.Engine.RingRotorSplitBiasNewFChoose

/-! # Finite grids and uniform bounds for local and distant candidates -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

def grid (m ρ : ℝ) := Finset.Icc ⌊-m/ρ⌋ ⌊m/ρ⌋

theorem grid_cover {m ρ t : ℝ} (hρ : 0 < ρ) (ht : |t| ≤ m) :
    ∃ i ∈ grid m ρ, |i*ρ-t| ≤ ρ := by
  refine ⟨⌊t/ρ⌋,Finset.mem_Icc.mpr ⟨Int.floor_mono
    (div_le_div_of_nonneg_right (abs_le.mp ht).1 hρ.le),Int.floor_mono
    (div_le_div_of_nonneg_right (abs_le.mp ht).2 hρ.le)⟩,?_⟩
  have h := (le_div_iff₀ hρ).mp (Int.floor_le (t/ρ))
  have h' := (div_lt_iff₀ hρ).mp (Int.lt_floor_add_one (t/ρ))
  rw [abs_le]
  constructor <;> linarith

theorem grid_size {m ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) {i : ℤ}
    (hi : i ∈ grid m ρ) : |i*ρ| ≤ m+1 := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
  have ha := (div_lt_iff₀ hρ).mp (Int.lt_floor_add_one (-m/ρ))
  have hb := (le_div_iff₀ hρ).mp (Int.floor_le (m/ρ))
  have hx := mul_le_mul_of_nonneg_right (Int.cast_le.mpr h₁) hρ.le
  have hy := mul_le_mul_of_nonneg_right (Int.cast_le.mpr h₂) hρ.le
  rw [abs_le]
  constructor <;> linarith

theorem grid_energy {s b : ι → ℝ} (hs : ∀ n, 0 ≤ s n) {ρ : ℝ}
    (he : P.energy s b ρ = 1) (i j : ℤ) :
    |((i-j:ℤ):ℝ)|^P.κ ≤ P.energy s b (i*ρ-j*ρ) := by
  by_cases h : i-j = 0
  · rw [h,Int.cast_zero,abs_zero,Real.zero_rpow P.small.ne']
    exact Finset.sum_nonneg fun n _ => cost_nonneg (hs n) _ _
  have h1 : (1:ℝ) ≤ |((i-j:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs h
  have hg := P.energy_grow hs b h1 ρ
  rw [he,mul_one] at hg
  refine hg.trans (P.energy_mono hs b ?_)
  rw [abs_mul,abs_abs,Int.cast_sub,← sub_mul,abs_mul]

def along (b : ι → ℝ) (t : ℝ) := fun n => b n*t

theorem deficit_sandwich {s b : ι → ℝ} (hs : ∀ n, s n ∈ Icc (0:ℝ) 1)
    {B L c C : ℝ} (hb : ∀ n, |b n| ≤ B)
    (h : ∀ z ∈ Icc (0:ℝ) 1, ∀ x : ℝ, |x| ≤ B*(2*L) →
      c * cost P.κ z x ≤ P.hellinger z x ∧ P.hellinger z x ≤ C * cost P.κ z x)
    {u v : ℝ} (hu : |u| ≤ L) (hv : |v| ≤ L) :
    c * P.energy s b (u-v) ≤ P.deficitSum s (along b u) (along b v) ∧
      P.deficitSum s (along b u) (along b v) ≤ C * P.energy s b (u-v) := by
  have hd (n : ι) : |b n*(u-v)| ≤ B*(2*L) := by
    rw [abs_mul]
    exact mul_le_mul (hb n) (by linarith [abs_sub u v]) (abs_nonneg _)
      ((abs_nonneg _).trans (hb n))
  unfold energy deficitSum along
  simp only [Finset.mul_sum,← mul_sub]
  exact ⟨Finset.sum_le_sum fun n _ => (h _ (hs n) _ (hd n)).1,
    Finset.sum_le_sum fun n _ => (h _ (hs n) _ (hd n)).2⟩

assert_kernel_only grid_cover
assert_kernel_only grid_size
assert_kernel_only grid_energy
assert_kernel_only deficit_sandwich
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
