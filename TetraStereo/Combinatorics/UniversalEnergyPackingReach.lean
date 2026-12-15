import TetraStereo.Combinatorics.UniversalEnergyPacking

/-!
# The sharper packing bound inside a connected component

Work in the relative metric on the allowed set. The points reachable
in at most i strict links form an open set for i positive. If this
set misses the target, connectedness supplies a boundary point in
the same component. This point is separated from the closure of the
preceding stage by at least the link threshold. The initial point
and one boundary point per failed stage therefore form a packing.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

open Set Metric

variable {X : Type} [MetricSpace X] {K : Set X} {x y z : X} {ε : ℝ} {N : ℕ}

theorem Centres.snoc {n : ℕ} {p : Fin (n+1) → X} (h : Centres K ε x y n p)
    (hz : z ∈ K) (hd : dist y z < 2*ε) :
    Centres K ε x z (n+1) (Fin.snoc p z) := by
  obtain ⟨h0,hn,hk,hs⟩ := h
  refine ⟨by simpa only [Fin.snoc_apply_zero],Fin.snoc_last _ _,?_,?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => rwa [Fin.snoc_last]
    | cast j => rw [Fin.snoc_castSucc]; exact hk j
  · intro i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_castSucc,hn,show (Fin.last n).succ = Fin.last (n+1) from rfl,
        Fin.snoc_last]
      exact hd
    | cast j =>
      rw [Fin.snoc_castSucc,show j.castSucc.succ = j.succ.castSucc from rfl,
        Fin.snoc_castSucc]
      exact hs j

private def stage (ε : ℝ) (x : X) : ℕ → Set X
  | 0 => {x}
  | n+1 => thickening (2*ε) (stage ε x n)

private theorem stage_mono (x : X) (he : 0 < ε) : Monotone (stage ε x) :=
  monotone_nat_of_le_succ fun n => self_subset_thickening (mul_pos zero_lt_two he) (stage ε x n)

private theorem stage_centres {u v : K} {n : ℕ} (h : v ∈ stage ε u n) :
    ∃ p, Centres K ε u.val v.val n p := by
  induction n generalizing v with
  | zero =>
    have hv : v = u := h
    subst v
    exact ⟨fun _ => u.val,rfl,rfl,fun _ => u.property,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp h
    obtain ⟨p,hp⟩ := ih hw
    rw [dist_comm] at hd
    exact ⟨_,hp.snoc v.property hd⟩

/-- Each failed positive stage has a boundary point in the component
that cannot be within one link of any earlier stage's closure. -/
private theorem stage_point (hy : y ∈ connectedComponent x) (he : 0 < ε)
    (hfail : y ∉ stage ε x N) (i : ℕ) (hi : i ≤ N) :
    ∃ z ∈ closure (stage ε x i), ∀ j < i, ∀ w ∈ closure (stage ε x j), 2*ε ≤ dist z w := by
  cases i with
  | zero => exact ⟨x,subset_closure (show x ∈ stage ε x 0 from rfl),by simp⟩
  | succ i =>
    have hx : x ∈ stage ε x (i+1) :=
      stage_mono x he (Nat.zero_le _) (show x ∈ stage ε x 0 from rfl)
    have boundary : ¬ closure (stage ε x (i+1)) ∩ connectedComponent x ⊆ stage ε x (i+1) := by
      intro sub
      have op : IsOpen (stage ε x (i+1)) := isOpen_thickening
      have cov := isPreconnected_connectedComponent.subset_of_closure_inter_subset op
        ⟨x,mem_connectedComponent,hx⟩ sub
      exact hfail (stage_mono x he hi (cov hy))
    obtain ⟨z,hz,hn⟩ := not_subset.mp boundary
    refine ⟨z,hz.1,?_⟩
    intro j hj w hw
    apply le_of_not_gt
    intro h
    apply hn
    rw [stage,← thickening_closure]
    exact mem_thickening_iff.mpr
      ⟨w,closure_mono (stage_mono x he (Nat.le_of_lt_succ hj)) hw,h⟩

/-- At most N links, for a packing bound N. The ambient metric can
be arbitrary and the allowed set need not be compact. -/
theorem connected_reach (hx : x ∈ K) (hy : y ∈ connectedComponentIn K x)
    (he : 0 < ε) (hn : ¬ Packing K ε (N+1)) :
    ∃ p, Centres K ε x y N p := by
  rw [connectedComponentIn_eq_image hx] at hy
  obtain ⟨v,hv,rfl⟩ := hy
  let u : K := ⟨x,hx⟩
  suffices v ∈ stage ε u N from stage_centres this
  by_contra hfail
  choose p hp far using fun i : Fin (N+1) =>
    stage_point hv he hfail i.val (Nat.le_of_lt_succ i.isLt)
  apply hn
  refine ⟨fun i => (p i).val,fun i => (p i).property,?_⟩
  intro i j hne
  rcases lt_or_gt_of_ne hne with lt|gt
  · rw [dist_comm]
    exact far j i.val lt (p i) (hp i)
  exact far i j.val gt (p j) (hp j)

assert_kernel_only Centres.snoc
assert_kernel_only connected_reach

end TetraStereo.Combinatorics.Universal.Energy
