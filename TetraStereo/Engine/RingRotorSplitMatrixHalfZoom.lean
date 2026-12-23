import TetraStereo.Engine.RingRotorSplitMatrixHalfWalk
import TetraStereo.Engine.RingRotorSplitDonskerRare

/-! # Exact time-change identity for each compact window of the whole walk -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Width
variable {Ω : Type*}

theorem zoom_eq (X : ℕ → Ω → ℝ) {T v L : ℝ} (hT : 0 < T) (hv : 0 < v) (hl : 0 < L)
    (ω : Ω) (t : Interval) (n : ℕ) (hn : T*L^2/v ≤ (n:ℝ)) :
    ∃ u : Interval, u.val = (T*L^2/v/n)*t.val ∧
      halfWalk X v L ω (T*t.val) = (√(n*v)/L)*fine X v n ω u := by
  have hp : 0 < T*L^2/v := by positivity
  have hn' : 0 < (n:ℝ) := hp.trans_le hn
  have hpos : 0 < n := by exact_mod_cast hn'
  have hu := div_pos hp hn'
  let u : Interval := ⟨(T*L^2/v/n)*t.val,mul_nonneg hu.le t.2.1,
    (mul_le_of_le_one_right hu.le t.2.2).trans ((div_le_one hn').mpr hn)⟩
  refine ⟨u,rfl,?_⟩
  have he : max (T*t.val) 0 * L^2 / v = u.val*n := by
    rw [max_eq_left (mul_nonneg hT.le t.2.1)]
    dsimp only [u]
    field_simp
  obtain ⟨i,hi,ht⟩ := polygon_index hpos u
  rw [halfWalk_at X hv hl _ _ (i := i) (by rw [he]; exact ht),he,
    fine,polygon_eval hpos _ u hi ht,ordinate,ordinate]
  have hz : 0 < √(n*v) := by positivity
  field_simp

assert_kernel_only zoom_eq
end TetraStereo.Engine.RingSaddle.Width
