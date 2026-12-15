import TetraStereo.Combinatorics.UniversalEnergyExhaustionCheck

/-!
# Local path connectedness of a locally closed energy sublevel

In a proper metric space, every point of a locally closed set has a
relative neighborhood in a single compact cut. If each cut admits
uniformly small connected subsets, the path construction on that cut
supplies arbitrarily local motions in the original set. The additional
hypothesis on the cuts follows from the formulas for energy sublevels.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.Exhaustion

open Set Metric Topology

section Metric

variable {X : Type} [MetricSpace X] [ProperSpace X] [Zero X] {K : Set X}

/-- A whole relative neighborhood fits into one finite stage. -/
theorem neighborhood_in_cut (hl : IsLocallyClosed K) {x : X} (hx : x ∈ K) :
    ∃ n : ℕ, ∃ r : ℝ, 0 < r ∧ K ∩ ball x r ⊆ cut K n := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hl.isOpen_coborder x (subset_coborder hx)
  have hc := (isCompact_closedBall x (r/2)).inter_right (isClosed_closure (s := K))
  have sub : closedBall x (r/2) ∩ closure K ⊆ K := by
    intro z hz
    have hw := hsub (closedBall_subset_ball (half_lt_self hr) hz.1)
    exact coborder_inter_closure (s := K) ▸ (show z ∈ coborder K ∩ closure K from ⟨hw,hz.2⟩)
  obtain ⟨n,hn⟩ := locallyClosed_iff.mp hl _ hc sub
  exact ⟨n,r/2,half_pos hr,fun z hz => hn ⟨ball_subset_closedBall hz.2,subset_closure hz.1⟩⟩

theorem locPathConnected_of_cuts (hl : IsLocallyClosed K)
    (small : ∀ n, SmallConnected (cut K n)) : LocPathConnectedSpace K := by
  rw [locPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro x U ho hx
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨n,s,hs,hsn⟩ := neighborhood_in_cut hl x.property
  have hx' : x.val ∈ cut K n := hsn ⟨x.property,mem_ball_self hs⟩
  obtain ⟨δ,hd,hjoin⟩ := small n _ (half_pos hr)
  apply Metric.mem_nhds_iff.mpr
  refine ⟨min δ (min s r),lt_min hd (lt_min hs hr),?_⟩
  intro y hy
  obtain ⟨hyd,hys,hyr⟩ := (show dist y x < δ ∧ dist y x < s ∧ dist y x < r by
    simpa only [mem_ball,lt_min_iff] using hy)
  have hy' : y.val ∈ cut K n := hsn ⟨y.property,hys⟩
  obtain ⟨S,hS,conn,hxS,hyS,diam⟩ := hjoin x.val hx' y.val hy'
    (by rw [dist_comm]; exact hyd)
  obtain ⟨γ,hγ⟩ := (small n).path_near (isCompact_cut K n).isClosed hS conn hxS hyS
    (half_pos hr)
  apply (Topology.IsInducing.subtypeVal.joinedIn_image hx (hsub (mem_ball.mpr hyr))).mp
  refine ⟨γ,?_⟩
  intro t
  obtain ⟨hk,z,hz,hdz⟩ := hγ t
  refine ⟨⟨γ t,hk.1⟩,hsub (mem_ball'.mpr ?_),rfl⟩
  change dist x.val (γ t) < r
  exact (dist_triangle _ z _).trans_lt
    ((add_lt_add_of_le_of_lt (diam _ hxS _ hz) hdz).trans_eq (add_halves r))

end Metric

variable {α : Type} [DecidableEq α] [Fintype α] (D : Formula α)
  (p : Potential α) (a : ℚ) (xs : List α) (full : ∀ i, i ∈ xs)
include full

theorem locally_path_connected (hl : IsLocallyClosed (below D p a)) :
    LocPathConnectedSpace (below D p a) := by
  apply locPathConnected_of_cuts hl
  intro n
  rw [← below_stage D p a xs full n]
  exact smallConnected_of_goodBall (compact_stage D p a xs full n)
    (Scale.all_good xs _ p a full)

theorem path_component_of_locallyClosed (hl : IsLocallyClosed (below D p a))
    {u v : α → ℝ} (hu : u ∈ below D p a) :
    JoinedIn (below D p a) u v ↔ v ∈ connectedComponentIn (below D p a) u := by
  haveI := locally_path_connected D p a xs full hl
  by_cases hv : v ∈ below D p a
  · exact joinedIn_iff_component hu hv
  exact ⟨fun h => (hv h.target_mem).elim,
    fun h => (hv (connectedComponentIn_subset _ _ h)).elim⟩

theorem search_iff_component (x y : α → ℚ) (hl : locallyClosedCheck D p a xs = true)
    (hx : realPoint x ∈ below D p a) :
    (∃ n, search D p a xs full x y n = some true) ↔
      realPoint y ∈ connectedComponentIn (below D p a) (realPoint x) :=
  (search_iff_checked D p a xs full x y hl).trans
    (path_component_of_locallyClosed D p a xs full ((locallyClosedCheck_iff D p a xs full).mp hl) hx)

assert_kernel_only neighborhood_in_cut
assert_kernel_only locPathConnected_of_cuts
assert_kernel_only locally_path_connected
assert_kernel_only path_component_of_locallyClosed
assert_kernel_only search_iff_component

end TetraStereo.Combinatorics.Universal.Energy.Exhaustion
