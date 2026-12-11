import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Mirror motion in a product chart

In the chart the reflection fixes the base and negates all normal coordinates.
The positive result keeps the base and the normal norm fixed, so it also
applies inside a smaller chart whenever that entire sphere is admissible.
The normal norm on the finite function space is the supremum norm.
-/

namespace TetraStereo.Combinatorics.MirrorMotionChart

open Set
open scoped unitInterval

variable {B : Type*}

/-- Reflection in the planar locus in the chart. -/
def mirror {k : ℕ} (x : B × (Fin k → ℝ)) : B × (Fin k → ℝ) := (x.1, -x.2)

theorem mirror_eq_self_iff {k : ℕ} (x : B × (Fin k → ℝ)) : mirror x = x ↔ x.2 = 0 := by
  constructor
  · intro h
    funext i
    have hi := congrArg (fun z : B × (Fin k → ℝ) => z.2 i) h
    change -(x.2 i) = x.2 i at hi
    change x.2 i = 0
    linarith
  · intro h
    rcases x with ⟨b,v⟩
    simp_all [mirror]

/-- Every continuous real observable that changes to its negative between
the endpoints vanishes somewhere along the path. -/
theorem path_hits_zero_of_opposite {X : Type*} [TopologicalSpace X] {a b : X}
    (f : X → ℝ) (hf : Continuous f) (h : f b = -f a) (p : Path a b) :
    ∃ t, f (p t) = 0 := by
  have hc : Continuous (fun t => f (p t)) := hf.comp p.continuous
  by_cases ha : 0 ≤ f a
  · apply intermediate_value_univ (1 : I) 0 hc
    simpa [h] using (show -f a ≤ 0 ∧ 0 ≤ f a by constructor <;> linarith)
  · apply intermediate_value_univ (0 : I) 1 hc
    simpa [h] using (show f a ≤ 0 ∧ 0 ≤ -f a by constructor <;> linarith)

variable [TopologicalSpace B]

/-- In codimension one every mirror path meets the planar locus, even if it
moves freely in the base. -/
theorem codim_one_path_hits_plane (b : B) (v : Fin 1 → ℝ)
    (p : Path (b,v) (mirror (b,v))) : ∃ t, (p t).2 = 0 := by
  obtain ⟨t, ht⟩ := path_hits_zero_of_opposite
    (fun z : B × (Fin 1 → ℝ) => z.2 0) (by fun_prop) rfl p
  refine ⟨t, ?_⟩
  funext i
  rw [Subsingleton.elim i 0]
  exact ht

/-- At least two normal directions suffice for a path with both the base and
the distance from the plane constant throughout. -/
theorem joined_mirror_fixed_radius {k : ℕ} (hk : 2 ≤ k) (b : B) (v : Fin k → ℝ) :
    JoinedIn {z : B × (Fin k → ℝ) | z.1 = b ∧ ‖z.2‖ = ‖v‖}
      (b,v) (mirror (b,v)) := by
  have hr : 1 < Module.rank ℝ (Fin k → ℝ) := by
    rw [rank_fin_fun]
    exact_mod_cast hk
  have hc := isPathConnected_sphere hr (0 : Fin k → ℝ) (norm_nonneg v)
  have hp := hc.joinedIn v (by simp) (-v) (by simp)
  apply (hp.map (f := fun w => (b,w)) (continuous_const.prodMk continuous_id)).mono
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨rfl, by simpa [Metric.mem_sphere] using hw⟩

/-- Every continuous scalar which changes sign under reflection has a zero
on each fixed-base normal sphere in dimension at least two. At a positive
radius this point is off the mirror plane. -/
theorem odd_scalar_zero_on_shell {k : ℕ} (hk : 2 ≤ k) (b : B) (v : Fin k → ℝ)
    (f : B × (Fin k → ℝ) → ℝ) (hf : Continuous f)
    (h : f (mirror (b,v)) = -f (b,v)) :
    ∃ w : Fin k → ℝ, ‖w‖ = ‖v‖ ∧ f (b,w) = 0 := by
  obtain ⟨p, hp⟩ := joined_mirror_fixed_radius hk b v
  obtain ⟨t, ht⟩ := path_hits_zero_of_opposite f hf h p
  obtain ⟨hb, hn⟩ := hp t
  exact ⟨(p t).2, hn, by simpa only [← hb, Prod.mk.eta] using ht⟩

/-- An off-plane point and its mirror lie in the same path component of the
off-plane chart exactly when there are at least two normal directions. -/
theorem joined_mirror_off_plane_iff {k : ℕ} (b : B) (v : Fin k → ℝ) (hv : v ≠ 0) :
    JoinedIn {z : B × (Fin k → ℝ) | z.2 ≠ 0} (b,v) (mirror (b,v)) ↔ 2 ≤ k := by
  constructor
  · rintro ⟨p, hp⟩
    by_contra! hk
    interval_cases k
    · exact hv (Subsingleton.elim _ _)
    · obtain ⟨t, ht⟩ := codim_one_path_hits_plane b v p
      exact hp t ht
  · intro hk
    apply (joined_mirror_fixed_radius hk b v).mono
    intro z hz hzero
    have he := hz.2
    rw [hzero, norm_zero] at he
    exact hv (norm_eq_zero.mp he.symm)

/-- Transport to an actual configuration space carrying a mirror-equivariant
homeomorphism onto the product chart. The statement is internal to that chart. -/
theorem chart_joined_mirror_iff {X : Type*} [TopologicalSpace X] {k : ℕ}
    (e : X ≃ₜ B × (Fin k → ℝ)) (m : X → X) (equivariance : ∀ x, e (m x) = mirror (e x))
    (x : X) (hx : m x ≠ x) : JoinedIn {y | m y ≠ y} x (m x) ↔ 2 ≤ k := by
  have free (y : X) : m y ≠ y ↔ (e y).2 ≠ 0 := by
    apply not_congr
    rw [← e.injective.eq_iff, equivariance, mirror_eq_self_iff]
  have im : e '' {y | m y ≠ y} = {z | z.2 ≠ 0} := by
    rw [show {y | m y ≠ y} = e ⁻¹' {z | z.2 ≠ 0} by
      ext y
      exact free y, e.image_preimage]
  have ht : m (m x) ≠ m x := (free _).mpr (by
    rw [equivariance]
    exact neg_ne_zero.mpr ((free x).mp hx))
  rw [← e.isInducing.joinedIn_image hx ht, im, equivariance]
  exact joined_mirror_off_plane_iff (e x).1 (e x).2 ((free x).mp hx)

end TetraStereo.Combinatorics.MirrorMotionChart
