import TetraStereo.Combinatorics.UniversalEnergyChain
import TetraStereo.Combinatorics.UniversalEnergyFence
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The compact limit of finite motions

For a compact allowed set, arbitrarily small positive tolerances on
distance to the set suffice to detect connected components. Edges of
each polygonal motion can lie outside the set, but at each point of
an edge some allowed configuration must remain within tolerance.
Local path connectedness of the allowed set upgrades this criterion
to actual continuous motion there. No convexity is assumed.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

open Set Metric

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {u v : X}

/-- One direction does not require compactness. -/
theorem chain_of_component (hu : u ∈ K) (h : v ∈ connectedComponentIn K u)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n p, Chain {z | ∃ w ∈ K, dist z w < ε} u v n p := by
  have eq : {z | ∃ w ∈ K, dist z w < ε} =
      {z | z ∈ (univ : Set X) ∧ infDist z K < ε} := by
    ext z
    simp only [mem_setOf_eq,mem_univ,true_and,infDist_lt_iff (show K.Nonempty from ⟨u,hu⟩)]
  rw [eq]
  refine chain_of_preconnected (show Convex ℝ (univ : Set X) from convex_univ)
    (continuous_infDist_pt K).continuousOn
    isPreconnected_connectedComponentIn ?_ (mem_connectedComponentIn hu) h
  intro z hz
  exact ⟨mem_univ _,by rwa [infDist_zero_of_mem (connectedComponentIn_subset K u hz)]⟩

/-- Compact disconnection persists throughout a positive range of
tolerances. This rules out continuous paths of any shape. -/
theorem no_path_near_of_split {X : Type} [MetricSpace X] {K : Set X} {u v : X}
    (hc : IsCompact K) (hu : u ∈ K) (hv : v ∈ K)
    (h : v ∉ connectedComponentIn K u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ≤ δ, ¬ JoinedIn {z | ∃ w ∈ K, dist z w < ε} u v := by
  obtain ⟨A,B,ha,hb,hd,hk,hua,hvb⟩ := (split_iff hc hu hv).mp h
  obtain ⟨δ,hδ,hsep⟩ := hd.exists_thickenings ha hb.isClosed
  refine ⟨δ,hδ,?_⟩
  rintro ε hε ⟨γ,hγ⟩
  have cover : range γ ⊆ thickening δ A ∪ thickening δ B := by
    rw [← thickening_union,← hk]
    rintro _ ⟨t,rfl⟩
    exact thickening_mono hε K (mem_thickening_iff.mpr (hγ t))
  obtain ⟨z,_,hzA,hzB⟩ := isPreconnected_range γ.continuous
    (thickening δ A) (thickening δ B) isOpen_thickening isOpen_thickening cover
    ⟨u,⟨0,γ.source⟩,self_subset_thickening hδ _ hua⟩
    ⟨v,⟨1,γ.target⟩,self_subset_thickening hδ _ hvb⟩
  exact Set.disjoint_left.mp hsep hzA hzB

theorem component_iff_chains (hc : IsCompact K) (hu : u ∈ K) (hv : v ∈ K) :
    v ∈ connectedComponentIn K u ↔
      ∀ ε : ℚ, 0 < ε → ∃ n p, Chain {z | ∃ w ∈ K, dist z w < (ε : ℝ)} u v n p := by
  constructor
  · intro h ε he
    exact chain_of_component hu h (by exact_mod_cast he)
  intro h
  by_contra hn
  obtain ⟨δ,hδ,hsep⟩ := no_path_near_of_split hc hu hv hn
  obtain ⟨ε,he,he'⟩ := exists_rat_btwn hδ
  obtain ⟨n,p,hp⟩ := h ε (by exact_mod_cast he)
  exact hsep ε he'.le hp.joinedIn

theorem joinedIn_iff_component {X : Type} [TopologicalSpace X] {K : Set X} {u v : X}
    [LocPathConnectedSpace K] (hu : u ∈ K) (hv : v ∈ K) :
    JoinedIn K u v ↔ v ∈ connectedComponentIn K u := by
  rw [joinedIn_iff_joined hu hv,← mem_pathComponent_iff,
    pathComponent_eq_connectedComponent,connectedComponentIn_eq_image hu]
  constructor
  · exact fun h => ⟨⟨v,hv⟩,h,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact hw

theorem joinedIn_iff_chains [LocPathConnectedSpace K] (hc : IsCompact K)
    (hu : u ∈ K) (hv : v ∈ K) :
    JoinedIn K u v ↔
      ∀ ε : ℚ, 0 < ε → ∃ n p, Chain {z | ∃ w ∈ K, dist z w < (ε : ℝ)} u v n p :=
  (joinedIn_iff_component hu hv).trans (component_iff_chains hc hu hv)

/-- A rational fence and a failed rational tolerance are equivalent
forms of the disconnection obstruction in finite coordinates. -/
theorem fence_iff_failed_tolerance {α : Type} [Fintype α]
    {K : Set (α → ℝ)} {u v : α → ℝ} (hc : IsCompact K) (hu : u ∈ K) (hv : v ∈ K) :
    (∃ f, Separates K u v f) ↔
      ∃ ε : ℚ, 0 < ε ∧ ∀ n p, ¬ Chain {z | ∃ w ∈ K, dist z w < (ε : ℝ)} u v n p := by
  rw [fence_iff hc hu hv,component_iff_chains hc hu hv]
  rw [not_forall]
  simp only [Classical.not_imp,not_exists]

assert_kernel_only chain_of_component
assert_kernel_only no_path_near_of_split
assert_kernel_only component_iff_chains
assert_kernel_only joinedIn_iff_component
assert_kernel_only joinedIn_iff_chains
assert_kernel_only fence_iff_failed_tolerance

end TetraStereo.Combinatorics.Universal.Energy
