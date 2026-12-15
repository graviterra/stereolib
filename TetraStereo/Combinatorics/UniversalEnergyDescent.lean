import TetraStereo.Combinatorics.UniversalEnergyPackingBound
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Descent of distance certifies a reliable tolerance

A component separated from the centre inside a small ball would
attain a positive local minimum of distance to the centre. Ruling
out such minima makes the intersection connected. A finite scale
then suffices for the component test by compactness.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

open Set Metric Filter Topology

variable {X : Type} [MetricSpace X] {K : Set X} {x y : X} {r ε : ℝ}

def GoodBall (K : Set X) (y : X) (r : ℝ) : Prop :=
  y ∈ K ∧ 0 < r ∧ ∀ w ∈ K, 0 < dist y w → dist y w < r → ¬ IsLocalMinOn (dist y) K w

def Reliable (K : Set X) (δ : ℝ) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, dist u v < 2*δ →
    ∃ y r, GoodBall K y r ∧ dist y u < r ∧ dist y v < r

theorem GoodBall.preconnected (h : GoodBall K y r) (hc : IsCompact K) :
    IsPreconnected (K ∩ ball y r) := by
  suffices connectedComponentIn (K ∩ ball y r) y = K ∩ ball y r by
    exact this ▸ isPreconnected_connectedComponentIn (F := K ∩ ball y r) (x := y)
  refine (connectedComponentIn_subset _ _).antisymm ?_
  rintro x ⟨hx,hxr⟩
  obtain ⟨d,hxd,hdr⟩ := exists_between (mem_ball'.mp hxr)
  have hd : 0 < d := dist_nonneg.trans_lt hxd
  let L := K ∩ closedBall y d
  have hL : IsCompact L := hc.inter_right isClosed_closedBall
  have hyL : y ∈ L := ⟨h.1,mem_closedBall_self hd.le⟩
  have hxL : x ∈ L := ⟨hx,mem_closedBall'.mpr hxd.le⟩
  have sub : L ⊆ K ∩ ball y r := inter_subset_inter_right _ (closedBall_subset_ball hdr)
  apply connectedComponentIn_mono y sub
  by_contra hn
  obtain ⟨A,B,ha,hb,hdis,hs,hyA,hxB⟩ := (split_iff hL hyL hxL).mp hn
  obtain ⟨w,hw,hmin⟩ := hb.exists_isMinOn ⟨x,hxB⟩ (continuous_const.dist continuous_id).continuousOn
  have hwL : w ∈ L := hs.symm ▸ (show w ∈ A ∪ B from Or.inr hw)
  have hwA : w ∉ A := fun hwa => Set.disjoint_left.mp hdis hwa hw
  have hwpos : 0 < dist y w := dist_pos.mpr (fun e => hwA (e ▸ hyA))
  have hwlt : dist y w < d := (hmin hxB).trans_lt hxd
  apply h.2.2 w hwL.1 hwpos (hwlt.trans hdr)
  change ∀ᶠ z in 𝓝[K] w, dist y w ≤ dist y z
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ha.isClosed.isOpen_compl.mem_nhds hwA),mem_nhdsWithin_of_mem_nhds
    (isOpen_ball.mem_nhds (mem_ball'.mpr hwlt))] with z hzk hza hzd
  have hz : z ∈ L := ⟨hzk,ball_subset_closedBall hzd⟩
  rw [hs] at hz
  exact hmin (hz.resolve_left hza)

theorem exists_common_good_ball (hc : IsCompact K) (h : ∀ y ∈ K, ∃ r, GoodBall K y r) :
    ∃ δ : ℝ, 0 < δ ∧ Reliable K δ := by
  choose radius good using (fun y : K => h y y.property)
  have cover : K ⊆ ⋃ y : K, ball y.val (radius y) := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (good ⟨z,hz⟩).2.1⟩
  obtain ⟨d,hd,hsub⟩ := lebesgue_number_lemma_of_metric hc (fun _ => isOpen_ball) cover
  refine ⟨d/2,half_pos hd,?_⟩
  intro u hu v _ huv
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at huv
  obtain ⟨y,hy⟩ := hsub u hu
  exact ⟨y,radius y,good y,mem_ball'.mp (hy (mem_ball_self hd)),
    mem_ball'.mp (hy (mem_ball'.mpr huv))⟩

/-- Consecutive centres must lie in the same component of the allowed
set. Induction along a finite sequence then joins both endpoints. -/
theorem Reliable.component (h : Reliable K ε) (hc : IsCompact K)
    {n : ℕ} {p : Fin (n+1) → X} (hp : Centres K ε x y n p) :
    y ∈ connectedComponentIn K x := by
  obtain ⟨h0,hn,hk,hd⟩ := hp
  have reach (i : Fin (n+1)) : p i ∈ connectedComponentIn K x := by
    induction i using Fin.induction with
    | zero => rw [← h0]; exact mem_connectedComponentIn (hk 0)
    | succ j ih =>
      obtain ⟨w,r,hw,ha,hb⟩ := h _ (hk j.castSucc) _ (hk j.succ) (hd j)
      rw [connectedComponentIn_eq ih]
      exact (hw.preconnected hc).subset_connectedComponentIn
        ⟨hk j.castSucc,mem_ball'.mpr ha⟩ inter_subset_left ⟨hk j.succ,mem_ball'.mpr hb⟩
  rw [← hn]
  exact reach _

theorem reliable_iff_component {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {x y : X} (hc : IsCompact K) (hx : x ∈ K) (hy : y ∈ K)
    (he : 0 < ε) (h : Reliable K ε) :
    JoinedIn {z | ∃ w ∈ K, dist z w < ε} x y ↔ y ∈ connectedComponentIn K x := by
  constructor
  · intro hp
    obtain ⟨N,hn⟩ := exists_not_packing hc he
    obtain ⟨p,hp⟩ := (path_near_iff_centres hx hy he hn).mp hp
    exact h.component hc hp
  · intro hxy
    obtain ⟨n,p,hp⟩ := chain_of_component hx hxy he
    exact hp.joinedIn

assert_kernel_only GoodBall.preconnected
assert_kernel_only exists_common_good_ball
assert_kernel_only Reliable.component
assert_kernel_only reliable_iff_component

end TetraStereo.Combinatorics.Universal.Energy
