import TetraStereo.Engine.RingRotorSplitWidthJoint

/-! # Extrema of the polygonal clock occur at sampled nodes -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open Split Split.Storage

variable {x : ℕ → ℝ} {v K : ℝ} {n : ℕ} {f : C(Interval,ℝ)}

def walkSum (x : ℕ → ℝ) (j : ℕ) := ∑ i ∈ Finset.range j, x i

/-- A clock path visits every normalized node and interpolates between adjacent nodes.
No assumption on the locations of its extrema is required. -/
structure Nodes (x : ℕ → ℝ) (n : ℕ) (v : ℝ) (f : C(Interval,ℝ)) : Prop where
  point : ∀ j ≤ n+1, ∃ t, f t = walkSum x j / level v n
  line : ∀ t, ∃ j ≤ n, ∃ a ∈ Icc (0:ℝ) 1,
    f t = ((1-a) * walkSum x j + a * walkSum x (j+1)) / level v n

lemma walkSum_succ (x : ℕ → ℝ) (j : ℕ) : walkSum x (j+1) = walkSum x j + x j :=
  Finset.sum_range_succ _ _

lemma walkSum_bound (hk : ∀ j, |x j| ≤ K) (j : ℕ) : |walkSum x j| ≤ j*K := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.range j) (fun i _ => hk i)

lemma Nodes.neg (h : Nodes x n v f) : Nodes (-x) n v (-f) := by
  have he j : walkSum (-x) j = -(walkSum x j) := by simp [walkSum]
  constructor
  · intro j hj
    obtain ⟨t,ht⟩ := h.point j hj
    exact ⟨t,by simp [he,ht,neg_div]⟩
  · intro t
    obtain ⟨j,hj,a,ha,he'⟩ := h.line t
    refine ⟨j,hj,a,ha,?_⟩
    rw [ContinuousMap.neg_apply,he',he,he]
    ring

lemma Nodes.upper (h : Nodes x n v f) (hv : 0 < v) (j : ℕ) (hj : j ≤ n+1) :
    walkSum x j ≤ level v n * peak f := by
  obtain ⟨t,ht⟩ := h.point j hj
  have hh : f t ≤ peak f := le_csSup (isCompact_range f.continuous).bddAbove ⟨t,rfl⟩
  rw [ht,div_le_iff₀ (by unfold level; positivity),mul_comm] at hh
  exact hh

lemma Nodes.hit (h : Nodes x n v f) (hv : 0 < v) :
    ∃ j ≤ n+1, level v n * peak f ≤ walkSum x j := by
  obtain ⟨j,hj,hh⟩ := Finset.exists_max_image (Finset.range (n+2)) (walkSum x)
    (Finset.nonempty_range_iff.mpr (by omega))
  have hp : 0 < level v n := by unfold level; positivity
  refine ⟨j,Nat.le_of_lt_succ (Finset.mem_range.mp hj),?_⟩
  rw [mul_comm,← le_div_iff₀ hp]
  haveI : Nonempty Interval := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨t,rfl⟩
  obtain ⟨k,hk,a,ha,he⟩ := h.line t
  rw [he]
  apply div_le_div_of_nonneg_right _ hp.le
  have ha' := mul_le_mul_of_nonneg_left (hh k (Finset.mem_range.mpr (by omega)))
    (sub_nonneg.mpr ha.2)
  have hb' := mul_le_mul_of_nonneg_left (hh (k+1) (Finset.mem_range.mpr (by omega))) ha.1
  linarith

assert_kernel_only Nodes.neg
assert_kernel_only Nodes.hit
assert_kernel_only Nodes.upper

end TetraStereo.Engine.RingSaddle.Width
