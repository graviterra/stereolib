import TetraStereo.Combinatorics.UniversalEnergyAccessSelect

/-!
# Local path connectedness from finite path components in balls

Suppose the points inaccessible from the centre inside a given ball
approached that centre. One of their path components would still
accumulate there. Continuous access from the centre contradicts the
choice of these points. Consequently the path component of the centre
contains a relative neighborhood of it.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

open Set Metric Topology Filter

variable {X : Type} [MetricSpace X] {K : Set X} {x : X} {r : ℝ}

theorem pathComponentIn_ball_mem_nhdsWithin
    (hf : ∀ s : ℝ, 0 < s → Finite (ZerothHomotopy (K ∩ ball x s : Set X)))
    (hx : x ∈ K) (hr : 0 < r) :
    pathComponentIn (K ∩ ball x r) x ∈ 𝓝[K] x := by
  let U := K ∩ ball x r
  let bad := U \ pathComponentIn U x
  have away : x ∉ closure bad := by
    intro h
    have sub : bad ⊆ K := diff_subset.trans inter_subset_left
    obtain ⟨y,hy,hyU,ha⟩ := Access.pick (hf _ hr) sub h hr
    obtain ⟨γ,hγ⟩ := Access.access hf hr hyU ha
    apply hy.2
    refine ⟨γ,?_⟩
    intro t
    by_cases ht : t = 0
    · rw [ht,γ.source]
      exact ⟨hx,mem_ball_self hr⟩
    exact hγ t ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),
    mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds away)]
      with y hy hyb ha
  by_contra hn
  exact ha (subset_closure (show y ∈ bad from ⟨⟨hy,hyb⟩,hn⟩))

/-- No local closedness, compactness, completeness or uniform bound on
the number of components is needed. -/
theorem locPathConnected_of_finite_balls
    (h : ∀ x ∈ K, ∀ r : ℝ, 0 < r → Finite (ZerothHomotopy (K ∩ ball x r : Set X))) :
    LocPathConnectedSpace K := by
  rw [locPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro x U ho hx
  obtain ⟨r,hr,hU⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (pathComponentIn_ball_mem_nhdsWithin (h x x.property) x.property hr)
  refine Metric.mem_nhds_iff.mpr ⟨s,hs,?_⟩
  intro y hy
  have hj : JoinedIn (K ∩ ball x.val r) x.val y.val := hsub ⟨hy,y.property⟩
  have hyU : y ∈ U := hU hj.target_mem.2
  apply (Topology.IsInducing.subtypeVal.joinedIn_image hx hyU).mp
  exact hj.mono fun z hz => ⟨⟨z,hz.1⟩,hU hz.2,rfl⟩

assert_kernel_only pathComponentIn_ball_mem_nhdsWithin
assert_kernel_only locPathConnected_of_finite_balls

end TetraStereo.Combinatorics.Universal.Energy
