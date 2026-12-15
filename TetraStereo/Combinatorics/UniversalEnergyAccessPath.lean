import TetraStereo.KernelOnly
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LeftRight

/-!
# Concatenating a sequence of shrinking paths

Put the nth path on [n,n+1] and use the time change 1/t − 1.
At the new initial time the path converges to the designated point.
This requires no compactness or completeness of the ambient space.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.Access

open Set Metric Topology Filter

variable {X : Type} [MetricSpace X] {p : ℕ → X}
  (γ : ∀ n, Path (p n) (p (n+1)))

noncomputable def ray (t : ℝ) := (γ ⌊t⌋₊).extend (t - ⌊t⌋₊)

theorem ray_mem (t : ℝ) : ray γ t ∈ range (γ ⌊t⌋₊) := by
  rw [← Path.extend_range]
  exact ⟨_,rfl⟩

theorem ray_start (t : ℝ) (ht : t ≤ 0) : ray γ t = p 0 := by
  rw [ray,Nat.floor_of_nonpos ht,Nat.cast_zero,sub_zero]
  exact (γ 0).extend_of_le_zero ht

theorem ray_eq (n : ℕ) {t : ℝ} (ht : t ∈ Icc (n : ℝ) (n+1)) :
    ray γ t = (γ n).extend (t-n) := by
  rcases ht.2.eq_or_lt with ht'|ht'
  · have h : t = ((n+1 : ℕ) : ℝ) := by rw [Nat.cast_add,Nat.cast_one]; exact ht'
    rw [ray,h,Nat.floor_natCast,sub_self,Path.extend_zero,Nat.cast_add,Nat.cast_one,
      add_sub_cancel_left,Path.extend_one]
  rw [ray,Nat.floor_eq_on_Ico n t ⟨ht.1,ht'⟩]

theorem ray_continuous : Continuous (ray γ) := by
  have initial (n : ℕ) : ContinuousOn (ray γ) (Iic (n : ℝ)) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      exact (continuousOn_const (c := p 0)).congr (fun t ht => ray_start γ t ht)
    | succ n ih =>
      rw [Nat.cast_succ,← Iic_union_Icc_eq_Iic (le_add_of_nonneg_right zero_le_one)]
      refine ih.union_of_isClosed ?_ isClosed_Iic isClosed_Icc
      exact ((γ n).continuous_extend.comp
        (continuous_id.sub (continuous_const (y := (n : ℝ))))).continuousOn.congr
          (fun _ ht => ray_eq γ n ht)
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact (initial n).continuousAt (Iic_mem_nhds hn)

variable {x : X} {S : Set X}

/-- Add the point at infinity of a ray as the initial point of a path. -/
theorem joined_of_ray {f : ℝ → X} (hf : Continuous f)
    (hs : ∀ t, f t ∈ S) (lim : Tendsto f atTop (𝓝 x)) :
    ∃ γ : Path x (f 0), ∀ t ≠ 0, γ t ∈ S := by
  let g := fun t : ℝ => if t = 0 then x else f (t⁻¹ - 1)
  have h0 : g 0 = x := if_pos rfl
  refine ⟨Path.ofLine (f := g) ?_ h0 (by simp [g]),?_⟩
  · intro t _
    by_cases ht : t = 0
    · subst t
      apply (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
      rw [ContinuousWithinAt,h0]
      have time : Tendsto (fun t : ℝ => t⁻¹ - 1) (𝓝[>] 0) atTop := by
        apply Filter.tendsto_atTop.2
        intro b
        filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (b+1))]
          with t ht
        exact le_sub_iff_add_le.mpr ht
      apply (lim.comp time).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (if_neg (ne_of_gt (show 0 < t from ht))).symm
    · have h : ContinuousAt (fun t : ℝ => f (t⁻¹ - 1)) t :=
        hf.continuousAt.comp ((continuousAt_id.inv₀ ht).sub continuousAt_const)
      apply (h.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [eventually_ne_nhds ht] with s hs
      exact if_neg hs
  · intro t ht
    have hne : t.val ≠ 0 := fun h => ht (Subtype.ext h)
    change g t ∈ S
    rw [show g t = f (t.val⁻¹ - 1) from if_neg hne]
    exact hs _

theorem join_shrinking {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (steps : ∀ n, JoinedIn (S ∩ ball x (r n)) (p n) (p (n+1))) :
    ∃ γ : Path x (p 0), ∀ t ≠ 0, γ t ∈ S := by
  choose γ hγ using steps
  have inside (t : ℝ) : ray γ t ∈ S ∩ ball x (r ⌊t⌋₊) :=
    range_subset_iff.mpr (hγ _) (ray_mem γ t)
  have lim : Tendsto (ray γ) atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [(hr.comp tendsto_nat_floor_atTop).eventually (gt_mem_nhds he)]
      with t ht
    exact (mem_ball.mp (inside t).2).trans ht
  rw [← ray_start γ 0 le_rfl]
  exact joined_of_ray (ray_continuous γ) (fun t => (inside t).1) lim

assert_kernel_only ray_continuous
assert_kernel_only joined_of_ray
assert_kernel_only join_shrinking

end TetraStereo.Combinatorics.Universal.Energy.Access
