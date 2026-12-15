import TetraStereo.Combinatorics.UniversalEnergyDescent
import TetraStereo.Combinatorics.UniversalEnergyArcBasic

/-!
# From descent to uniform local connectedness

All smaller concentric balls inherit the descent condition, so they
give a connected neighborhood basis on the allowed set. Compactness
turns that basis into a single distance bound at each target scale.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

open Set Metric Topology

variable {X : Type} [MetricSpace X] {K : Set X} {x : X} {r s : ℝ}

theorem GoodBall.shrink (h : GoodBall K x r) (hs : 0 < s) (hle : s ≤ r) :
    GoodBall K x s :=
  ⟨h.1,hs,fun w hw hp hd => h.2.2 w hw hp (hd.trans_le hle)⟩

theorem locallyConnected_of_goodBall (hc : IsCompact K) (h : ∀ y ∈ K, ∃ r, GoodBall K y r) :
    LocallyConnectedSpace K := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro u U hu
  obtain ⟨r,hr⟩ := h u u.property
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp hu
  have hp := lt_min hr.2.1 hs
  refine ⟨ball u (min r s),ball_mem_nhds u hp,?_,
    (ball_subset_ball (min_le_right _ _)).trans hsub⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,Subtype.image_ball,inter_comm]
  exact (hr.shrink hp (min_le_left _ _)).preconnected hc

/-- A compact metric set with connected neighborhood bases admits
uniformly small connected sets containing any sufficiently close pair. -/
theorem smallConnected_of_locallyConnected [LocallyConnectedSpace K] (hc : IsCompact K) :
    SmallConnected K := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  intro ε he
  choose U hU ho hu hcU using fun u : K =>
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace K) u (ball u (ε/2)) (ball_mem_nhds u (half_pos he))
  have cover : (univ : Set K) ⊆ ⋃ u, U u := fun u _ => mem_iUnion.mpr ⟨u,hu u⟩
  obtain ⟨δ,hd,hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho cover
  refine ⟨δ,hd,?_⟩
  intro x hx y hy hxy
  obtain ⟨u,hsub⟩ := hδ ⟨x,hx⟩ (mem_univ _)
  refine ⟨Subtype.val '' U u,?_,(hcU u).isPreconnected.image _ continuous_subtype_val.continuousOn,
    ⟨⟨x,hx⟩,hsub (mem_ball_self hd),rfl⟩,⟨⟨y,hy⟩,hsub (mem_ball'.mpr hxy),rfl⟩,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact z.property
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    change dist a b ≤ ε
    exact (dist_triangle_right a b u).trans
      ((add_lt_add (mem_ball.mp (hU u ha)) (mem_ball.mp (hU u hb))).le.trans_eq
        (add_halves ε))

theorem smallConnected_of_goodBall (hc : IsCompact K) (h : ∀ y ∈ K, ∃ r, GoodBall K y r) :
    SmallConnected K := by
  haveI := locallyConnected_of_goodBall hc h
  exact smallConnected_of_locallyConnected hc

assert_kernel_only GoodBall.shrink
assert_kernel_only locallyConnected_of_goodBall
assert_kernel_only smallConnected_of_locallyConnected
assert_kernel_only smallConnected_of_goodBall

end TetraStereo.Combinatorics.Universal.Energy
