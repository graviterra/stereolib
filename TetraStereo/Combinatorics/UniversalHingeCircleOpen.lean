import TetraStereo.Combinatorics.UniversalHingeCircleMove

/-! # Preserving a nearby hinge placement

For fixed side lengths and strict triangles, projecting away the free
site is locally open in the two anchors. This permits inductive lifting
of admissible perturbations while retaining open spatial restrictions. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology

theorem circle_open (a b : V) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    {x : V} (hx : ‖x-a‖ = r) (hy : ‖x-b‖ = s) {U : Set V} (ho : IsOpen U) (mem : x ∈ U) :
    ∀ᶠ z : V × V in 𝓝 (a,b), ∃ y ∈ U, ‖y-z.1‖ = r ∧ ‖y-z.2‖ = s := by
  obtain ⟨e,c,ok⟩ := move_spec a b r s hr hs ab h1 h2 h3 hx hy
  have near : ∀ᶠ z : V × V in 𝓝 (a,b), move x a b r s z ∈ U :=
    c.preimage_mem_nhds (ho.mem_nhds (by rwa [e]))
  filter_upwards [near,ok] with z h g
  exact ⟨_,h,g⟩

theorem circle_near (a b : V) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    {x : V} (hx : ‖x-a‖ = r) (hy : ‖x-b‖ = s) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a' b' : V, ‖a'-a‖ < δ → ‖b'-b‖ < δ →
      ∃ y : V, ‖y-x‖ < ε ∧ ‖y-a'‖ = r ∧ ‖y-b'‖ = s := by
  have near := circle_open a b r s hr hs ab h1 h2 h3 hx hy
    Metric.isOpen_ball (Metric.mem_ball_self he)
  obtain ⟨δ,d,h⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨δ,d,fun a' b' u v => ?_⟩
  have f : dist (a',b') (a,b) < δ := by
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_lt u v
  obtain ⟨y,g,w⟩ := h f
  exact ⟨y,by simpa [Metric.mem_ball,dist_eq_norm] using g,w⟩

assert_kernel_only circle_open
assert_kernel_only circle_near
end
end TetraStereo.Combinatorics.Universal.Hinge
