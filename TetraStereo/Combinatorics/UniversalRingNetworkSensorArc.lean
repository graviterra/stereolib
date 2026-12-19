import TetraStereo.Combinatorics.UniversalRingNetworkSensorAnalyticFixed
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# A single straight line of symmetry-breaking parameters

Start anywhere in one connected open analytic chart. Every symmetry
that can break anywhere on this branch breaks simultaneously along
an open dense set of parameter directions, on both sides of the start.
The small time interval may depend on the direction. Straightness refers
to parameters, not to Cartesian motion of atoms.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorAnalytic
open HexagonStrip Filter Topology Set Equiv Flex
noncomputable section

variable {I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} {F : X → Table I} {S : Set (Perm I)} {x v : X} {r : ℝ}

def directions (U : Set X) (F : X → Table I) (S : Set (Perm I)) (x : X) : Set X :=
  {v | ∀ᶠ t in 𝓝[≠] (0 : ℝ), x + t • v ∈ avoid U F S}

theorem line_tends (x v : X) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) := by
  have h : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))

/-- A single good point in a convex ball certifies a punctured
interval of good points on the whole line passing through it. -/
theorem Chart.certify (h : Chart U F) (fin : S.Finite) (pos : 0 < r)
    (sub : Metric.ball x r ⊆ U) {s : ℝ} (ball : x + s • v ∈ Metric.ball x r)
    (ok : x + s • v ∈ avoid U F S) : v ∈ directions U F S x := by
  let f : ℝ → X := fun t => x + t • v
  let T := f ⁻¹' Metric.ball x r
  have cv : Convex ℝ T :=
    ((convex_ball x r).translate_preimage_right x).linear_preimage
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v)
  have zero : (0:ℝ) ∈ T := by simpa [T,f] using pos
  have line : AnalyticOnNhd ℝ f T :=
    analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)
  have along (ij : I × I) : AnalyticOnNhd ℝ (fun t => F (f t) ij) T :=
    (h.entry ij).comp line (fun _ a => sub a)
  have split : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ g ∈ S, g ∉ mask (F (f t)) := by
    refine (eventually_all_finite fin).mpr fun g a => ?_
    by_contra bad
    have hit : ∃ᶠ t in 𝓝[≠] (0:ℝ), g ∈ mask (F (f t)) := bad
    apply ok.2 g a
    intro i j
    exact (along (g i,g j)).eqOn_of_preconnected_of_frequently_eq (along (i,j))
      cv.isPreconnected zero (hit.mono fun _ w => w i j) (show s ∈ T from ball)
  have near := (line_tends x v).eventually (Metric.ball_mem_nhds x pos)
  exact (near.and split).mono fun _ j => ⟨sub j.1,j.2⟩

theorem Chart.directions_open (h : Chart U F) (fin : S.Finite) (u : x ∈ U) :
    IsOpen (directions U F S x) := by
  obtain ⟨ρ,p,b⟩ := Metric.mem_nhds_iff.mp (h.region.mem_nhds u)
  rw [isOpen_iff_eventually]
  intro w ok
  have m : ∀ᶠ t in 𝓝[≠] (0:ℝ), x + t • w ∈ avoid U F S := ok
  obtain ⟨t,a,d⟩ := (m.and ((line_tends x w).eventually
    (Metric.ball_mem_nhds x p))).exists
  have c : Continuous (fun z : X => x + t • z) := by fun_prop
  have op := (h.avoid_open fin).inter (Metric.isOpen_ball (x := x) (ε := ρ))
  exact ((c.tendsto w).eventually (op.eventually_mem ⟨a,d⟩)).mono fun _ e =>
    h.certify fin p b e.2 e.1

theorem Chart.directions_dense (h : Chart U F) (fin : S.Finite) (u : x ∈ U)
    (split : ∀ g ∈ S, ∃ z ∈ U, g ∉ mask (F z)) :
    Dense (directions U F S x) := by
  obtain ⟨ρ,p,b⟩ := Metric.mem_nhds_iff.mp (h.region.mem_nhds u)
  rw [dense_iff_inter_open]
  rintro W op ⟨w,m⟩
  obtain ⟨t,d,n⟩ := (((line_tends x w).eventually
    (Metric.ball_mem_nhds x p)).and eventually_mem_nhdsWithin).exists
  have nt : t ≠ 0 := n
  have image : IsOpen ((fun z : X => x + t • z) '' W) :=
    ((isOpenMap_add_left x).comp (isOpenMap_smul₀ nt)) _ op
  obtain ⟨_,⟨a,⟨z,j,rfl⟩⟩,k⟩ := h.meet fin split (Metric.isOpen_ball.inter image)
    ⟨x + t • w,b d,d,w,m,rfl⟩
  exact ⟨z,j,h.certify fin p b a k⟩

assert_kernel_only line_tends
assert_kernel_only Chart.certify
assert_kernel_only Chart.directions_open
assert_kernel_only Chart.directions_dense

end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorAnalytic

