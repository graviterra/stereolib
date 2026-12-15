import TetraStereo.Combinatorics.UniversalEnergyComponent
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen

/-!
# Finite straight-segment certificates for strict energy sublevels

A continuous motion in a convex allowed set can be replaced by a
polygonal motion with the same endpoints below the same strict
threshold. The vertices may be real, and there is no a priori
bound on their number. Local convex neighborhoods of the strict
sublevel suffice, including at the boundary of the allowed set.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

open Set Filter Topology Metric

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K S : Set X} {x y z : X} {n : ℕ} {p : Fin (n+1) → X}

/-- Each edge lies in S in its entirety. Membership of the initial point
is explicit so that a zero-edge certificate still has to be feasible. -/
def Chain (S : Set X) (x y : X) (n : ℕ) (p : Fin (n+1) → X) : Prop :=
  p 0 = x ∧ p (Fin.last n) = y ∧ x ∈ S ∧
    ∀ i : Fin n, segment ℝ (p i.castSucc) (p i.succ) ⊆ S

theorem Chain.joinedIn (h : Chain S x y n p) : JoinedIn S x y := by
  obtain ⟨h0,hn,hx,hs⟩ := h
  have reach (i : Fin (n+1)) : JoinedIn S x (p i) := by
    induction i using Fin.induction with
    | zero => rw [h0]; exact JoinedIn.refl hx
    | succ j ih => exact ih.trans (JoinedIn.of_segment_subset (hs j))
  rw [← hn]
  exact reach _

theorem Chain.snoc (h : Chain S x y n p) (e : segment ℝ y z ⊆ S) :
    Chain S x z (n+1) (Fin.snoc p z) := by
  obtain ⟨h0,hn,hx,hs⟩ := h
  refine ⟨by simpa only [Fin.snoc_apply_zero],Fin.snoc_last _ _,hx,?_⟩
  intro i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_castSucc,hn,show (Fin.last n).succ = Fin.last (n+1) from rfl,
      Fin.snoc_last]
    exact e
  | cast j =>
    rw [Fin.snoc_castSucc,show j.castSucc.succ = j.succ.castSucc from rfl,
      Fin.snoc_castSucc]
    exact hs j

/-- This also applies to convex sets with empty ambient interior. -/
theorem convex_locPathConnectedSpace (hk : Convex ℝ K) :
    LocPathConnectedSpace K := by
  refine LocPathConnectedSpace.of_bases (fun x : K => Metric.nhds_basis_ball (x := x)) ?_
  intro x r hr
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff,Subtype.image_ball]
  exact ((convex_ball _ _).inter hk).isPathConnected ⟨x,mem_ball_self hr,x.property⟩

variable {E : X → ℝ} {b : ℝ}

/-- The existence proof needs only a preconnected set containing both
endpoints below the threshold. The resulting vertices and edges need
not lie in that smaller set. -/
theorem chain_of_preconnected (hk : Convex ℝ K) (he : ContinuousOn E K)
    {T : Set X} (ht : IsPreconnected T) (hsub : T ⊆ {z | z ∈ K ∧ E z < b})
    (hx : x ∈ T) (hy : y ∈ T) :
    ∃ n p, Chain {z | z ∈ K ∧ E z < b} x y n p := by
  let U := {z | z ∈ K ∧ E z < b}
  let R (z : X) := ∃ n p, Chain U x z n p
  have extend {u v : X} (h : segment ℝ u v ⊆ U) : R u → R v := by
    rintro ⟨n,p,hp⟩
    exact ⟨n+1,_,hp.snoc h⟩
  have start : R x := ⟨0,fun _ => x,rfl,rfl,hsub hx,fun i => Fin.elim0 i⟩
  suffices R x → R y from this start
  refine ht.induction₂' (fun u v => R u → R v) ?_
    (fun _ _ _ _ _ _ huv hvw => hvw ∘ huv) hx hy
  intro u hu
  obtain ⟨huk,hue⟩ := hsub hu
  have hsmall : {z | E z < b} ∈ 𝓝[K] u := he u huk (gt_mem_nhds hue)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhdsWithin_iff.mp hsmall
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hr),
    self_mem_nhdsWithin] with v hv hvt
  have hs : segment ℝ u v ⊆ ball u r ∩ K :=
    ((convex_ball _ _).inter hk).segment_subset ⟨mem_ball_self hr,huk⟩ ⟨hv,(hsub hvt).1⟩
  have e : segment ℝ u v ⊆ U := fun _ h => ⟨(hs h).2,hball (hs h)⟩
  exact ⟨extend e,extend (by rw [segment_symm]; exact e)⟩

theorem path_iff_chain (hk : Convex ℝ K) (he : ContinuousOn E K) :
    JoinedIn {z | z ∈ K ∧ E z < b} x y ↔
      ∃ n p, Chain {z | z ∈ K ∧ E z < b} x y n p := by
  constructor
  · rintro ⟨γ,hγ⟩
    exact chain_of_preconnected hk he (isPreconnected_range γ.continuous)
      (range_subset_iff.mpr hγ) ⟨0,γ.source⟩ ⟨1,γ.target⟩
  · rintro ⟨n,p,h⟩
    exact h.joinedIn

assert_kernel_only Chain.joinedIn
assert_kernel_only Chain.snoc
assert_kernel_only convex_locPathConnectedSpace
assert_kernel_only chain_of_preconnected
assert_kernel_only path_iff_chain

end TetraStereo.Combinatorics.Universal.Energy
