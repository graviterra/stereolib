import TetraStereo.Engine.RingRotorSplitTestingRecovery
import TetraStereo.Engine.RingRotorSplitStream

/-! # Testing and exact recovery on the infinite forced trajectory -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Scheme
open MeasureTheory Bridge Filter Topology

variable (M : Scheme) (s : ℕ → ℝ × ℝ) (q : ℝ)

/-- One prefix at a time, the physical trajectory realizes the finite
Gaussian experiments used in the consistency and recovery theorems. -/
theorem full_prefixes (hs : ∀ i, 0 ≤ (s i).2) :
    prefixes (M.full s q) (fun n => M.statistic (segment s 0 n) q)
      (fun n => precision M.a (segment s 0 n)) := by
  intro n
  simp only [M.marginal]
  exact M.forced (segment_valid hs 0 n) q

/-- Unbounded finite information implies a single almost-sure decoder
for the entire unknown normalized velocity. -/
theorem full_recovery (hs : ∀ i, 0 ≤ (s i).2)
    (hj : ∀ b, ∃ n, b ≤ precision M.a (segment s 0 n)) :
    ∃ D : Record → ℝ, Measurable D ∧ ∀ d, ∀ᵐ y ∂M.full s q d, D y = d :=
  recovery_of_unbounded cut_meas (M.full_prefixes s q hs) hj

theorem full_singular (hs : ∀ i, 0 ≤ (s i).2)
    (hj : ∀ b, ∃ n, b ≤ precision M.a (segment s 0 n)) {u v : ℝ} (huv : u ≠ v) :
    M.full s q u ⟂ₘ M.full s q v :=
  singular_of_unbounded cut_meas (M.full_prefixes s q hs) hj huv

/-- Consistency for even one pair of distinct launches forces exact
recovery of every launch by a single full-record decoder. -/
theorem recovery_of_one_pair (hs : ∀ i, 0 ≤ (s i).2) {u v : ℝ} (huv : u ≠ v)
    (hp : ConsistentTests (A := fun _ => Record)
      (fun n => M.positions (segment s 0 n) q) u v) :
    ∃ D : Record → ℝ, Measurable D ∧ ∀ d, ∀ᵐ y ∂M.full s q d, D y = d := by
  have ht := (M.consistent_iff (xs := fun n => segment s 0 n)
    (fun n => segment_valid hs 0 n) q huv).mp hp
  simp only [M.information_eq (segment_valid hs 0 _)] at ht
  exact M.full_recovery s q hs (fun b => (ht.eventually (eventually_ge_atTop b)).exists)

/-- One positive first displacement variance suffices for a uniform
information ceiling and strictly positive optimal error, including rules
which use the entire infinite record. -/
theorem full_testing (hs : ∀ i, 0 ≤ (s i).2) (he : 0 < (s 0).2) :
    ∃ J ≤ M.a^2+(s 0).1^2/(s 0).2, 0 ≤ J ∧
      Tendsto (fun n => M.information (segment s 0 n) q 0) atTop (𝓝 J) ∧
      ∀ u v,
      0 < testingError u v J ∧
      OptimalError (M.full s q u) (M.full s q v) (testingError u v J) := by
  obtain ⟨J,hb,ht⟩ := (backward M q 0 hs).2.2 he
  have hj := ht
  simp only [M.information_eq (segment_valid hs _ _)] at hj
  have h := M.infinite s q hs he hj
  exact ⟨J,hb,h.nonneg,ht,fun u v => ⟨normalCDF_pos _,h.testing u v⟩⟩

assert_kernel_only full_recovery
assert_kernel_only full_singular
assert_kernel_only recovery_of_one_pair
assert_kernel_only full_testing
end TetraStereo.Engine.RingSaddle.Launch.Scheme
