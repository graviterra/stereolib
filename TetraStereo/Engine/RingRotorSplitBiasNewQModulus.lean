import TetraStereo.Engine.RingRotorSplitBiasNewQFull

/-! # Uniform continuity on the rational points of each compact interval -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
namespace Dyadic
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℚ → Ω → ℝ}
    {C : ℝ} {s t : ℚ} {n m : ℕ}

variable {w : Ω}
omit [MeasurableSpace Ω] in
theorem adjacent (hw : w ∉ failed X m n) (i : ℤ) (hi : i ∈ cells m n) :
    dist (X (point n i) w) (X (point n (i+1)) w) ≤ damping^n := by
  rw [dist_comm]
  exact le_of_not_gt fun hh => hw (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hh.le⟩⟩)

omit [MeasurableSpace Ω] in
theorem child (hw : w ∉ failed X m (n+1)) (q : ℚ) (hq : |(q:ℝ)| < m) :
    dist (X (snap n q) w) (X (snap (n+1) q) w) ≤ damping^(n+1) := by
  rcases refine_step n q with h|⟨h,_⟩
  · rw [h,dist_self]
    exact pow_nonneg damp_pos.le _
  have hi := Finset.mem_Ico.mp (member hq n)
  have he : snap n q = point (n+1) (2*idx n q) := by
    simp only [snap,point,Int.cast_mul,Int.cast_ofNat,pow_succ]
    field_simp
  rw [h,he]
  apply adjacent hw
  rw [cells,Finset.mem_Ico,pow_succ]
  constructor <;> linarith

omit [MeasurableSpace Ω] in
theorem trace (hw : w ∈ regular X) (h : ∀ j ≥ n, w ∉ failed X m j)
    (q : ℚ) (hq : |(q:ℝ)| < m) :
    dist (X (snap n q) w) (X q w) ≤ damping^(n+1)/(1-damping) := by
  have h₁ (k : ℕ) : dist (X (snap (n+k) q) w) (X (snap (n+(k+1)) q) w) ≤
      damping^(n+1) * damping^k := by
    rw [← pow_add,show n+1+k = n+k+1 by omega]
    exact child (h _ (by omega)) q hq
  exact dist_le_of_le_geometric_of_tendsto₀ damping _ damp_lt
    (f := fun k => X (snap (n+k) q) w) h₁ ((hw.1 q).comp (show Tendsto (fun j : ℕ => n+j) atTop atTop from tendsto_atTop_mono (fun j => Nat.le_add_left _ _) tendsto_id))

omit [MeasurableSpace Ω] in
theorem neighbors (hw : w ∉ failed X m n) (hs : |(s:ℝ)| < m) (ht : |(t:ℝ)| < m)
    (hd : dist (s:ℝ) t < 1/2^n) :
    dist (X (snap n s) w) (X (snap n t) w) ≤ damping^n := by
  have hu (a b : ℚ) (h : dist (a:ℝ) b < 1/2^n) : idx n a < idx n b + 2 := by
    rw [Real.dist_eq,lt_div_iff₀ (by positivity)] at h
    rw [idx,idx,Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one ((b:ℝ)*2^n),
      mul_le_mul_of_nonneg_right (le_abs_self ((a:ℝ)-b)) (by positivity : (0:ℝ) ≤ 2^n)]
  have h₁ := hu s t hd
  have h₂ := hu t s (by rwa [dist_comm])
  unfold snap
  rcases lt_trichotomy (idx n s) (idx n t) with h|h|h
  · rw [show idx n t = idx n s+1 by omega]
    exact adjacent hw _ (member hs _)
  · rw [h,dist_self]
    exact pow_nonneg damp_pos.le _
  rw [dist_comm,show idx n s = idx n t+1 by omega]
  exact adjacent hw _ (member ht _)

assert_kernel_only trace
assert_kernel_only neighbors
end Dyadic
end TetraStereo.Engine.RingSaddle.Wiener
