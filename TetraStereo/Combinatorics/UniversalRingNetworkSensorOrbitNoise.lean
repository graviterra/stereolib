import TetraStereo.Combinatorics.UniversalRingNetworkSensorOrbitBudget

/-!
# The exact breakdown radius is half a difference of readings

Fix a proper target and a threshold budget. If the target is attainable
without errors, there is a positive critical radius. It is half a difference
of two original readings and feasibility fails at the endpoint itself.
The threshold family may be redesigned at every radius.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorOrbit
open Equiv Set
noncomputable section

variable {J A I : Type} {E : J → ℝ} {R : A → J → J → Prop}
  {r s : ℝ} {K H : Set A} {n : ℕ}

def gap (E : J → ℝ) (p : J × J) := (E p.2 - E p.1) / 2

/-- The truth table of strict gap comparisons is a sufficient statistic
for every threshold budget at once. -/
theorem transfer [Fintype J] (steps : ∀ p, r < gap E p → s < gap E p)
    (h : Covers K H R E r n) : Covers K H R E s n := by
  let f (t : ℝ) := t + r - s
  obtain ⟨U,sub,c,m⟩ := h
  have shift_cut (t) (ht : t ∈ U) :
      f t ∈ grid (combined R H) E s ∧
        ∀ Q, t ∈ separates Q E r → f t ∈ separates Q E s := by
    obtain ⟨⟨z,rfl⟩,safe⟩ := sub ht
    rw [show f (E z - r) = E z - s by unfold f; ring]
    have promote (x : J) (v : E x + r < E z - r) : E x + s < E z - s := by
      have l : r < gap E (x,z) := by unfold gap; dsimp; linarith only [v]
      have u := steps (x,z) l
      change s < (E z - E x) / 2 at u
      linarith
    refine ⟨⟨⟨z,rfl⟩,?_⟩,?_⟩
    · rintro ⟨x,y,e,ne,a,b⟩
      apply safe
      refine ⟨x,y,e,ne,?_,?_⟩
      · linarith only [a]
      by_contra! q
      rcases le_total (E x) (E y) with d|d
      · rw [max_eq_right d] at q b
        exact (promote y q).not_ge b
      rw [max_eq_left d] at q b
      exact (promote x q).not_ge b
    rintro Q ⟨x,y,e,a,b⟩
    exact ⟨x,y,e,promote _ a,by linarith only [b]⟩
  have small : U.Finite := by
    -- Only this finiteness step uses the finite sensor type.
    exact (grid_size _ _ _).1.subset sub
  refine ⟨f '' U,?_,(Set.ncard_image_le small).trans c,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact (shift_cut t ht).1
  intro g hg
  obtain ⟨t,ht,b⟩ := m g hg
  exact ⟨f t,⟨_,ht,rfl⟩,(shift_cut t ht).2 _ b⟩

variable [Fintype J]

private theorem failure (zero : Covers K H R E 0 n) (bad : ¬ Covers K H R E s n) :
    ∃ p, 0 < gap E p ∧ gap E p ≤ s ∧ ¬ Covers K H R E (gap E p) n := by
  classical
  let P := Finset.univ.filter (fun p => 0 < gap E p ∧ gap E p ≤ s)
  have ne : P.Nonempty := by
    by_contra none
    apply bad
    apply transfer _ zero
    intro p a
    exact lt_of_not_ge fun b => none ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b⟩⟩
  obtain ⟨p,m,maximal⟩ := P.exists_max_image (gap E) ne
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp m).2
  refine ⟨p,a,b,fun h => bad (transfer ?_ h)⟩
  intro q more
  exact lt_of_not_ge fun d => more.not_ge
    (maximal q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.trans more,d⟩))

theorem noise_limit (out : ∃ a ∈ K, a ∉ H) (zero : Covers K H R E 0 n) :
    ∃ p, 0 < gap E p ∧ ∀ r, Covers K H R E r n ↔ r < gap E p := by
  classical
  obtain ⟨a,k,no⟩ := out
  obtain ⟨b,upper⟩ := (Set.finite_range (gap E)).bddAbove
  have high : ¬ Covers K H R E b n := by
    rintro ⟨_,_,_,hit⟩
    obtain ⟨_,_,i,j,_,l,u⟩ := hit a ⟨k,no⟩
    have lim : (E j - E i)/2 ≤ b := upper ⟨(i,j),rfl⟩
    linarith
  let P := Finset.univ.filter fun p => 0 < gap E p ∧ ¬ Covers K H R E (gap E p) n
  obtain ⟨z,u,_,w⟩ := failure zero high
  have ne : P.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,w⟩⟩
  obtain ⟨p,m,least⟩ := P.exists_min_image (gap E) ne
  obtain ⟨a',no'⟩ := (Finset.mem_filter.mp m).2
  refine ⟨p,a',fun r => ⟨fun v => lt_of_not_ge fun e =>
    no' (transfer (fun _ f => lt_of_le_of_lt e f) v),?_⟩⟩
  intro lt
  by_contra err
  obtain ⟨q,pos,le,lost⟩ := failure zero err
  exact (le.trans_lt lt).not_ge
    (least q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos,lost⟩))

/-- For readings in ångströms the same units apply to both the uncertainty
and the limiting half-gap. For squared distances both are in Å². -/
theorem ring_limit [Fintype I] {G L : Set (Perm I)} {D : Table I}
    (sub : L ⊆ G) (out : ∃ g ∈ G, g ∉ L)
    (zero : ∃ T : Set ℝ, T.Finite ∧ T.ncard ≤ n ∧ observed G D T = L) :
    ∃ i j, D i < D j ∧ ∀ r : ℝ, 0 ≤ r →
      ((∃ T : Set ℝ, T.Finite ∧ T.ncard ≤ n ∧ ∀ F, Within D F r → observed G F T = L) ↔
        r < (D j - D i)/2) := by
  have z : Covers G L action D 0 n := by
    rw [← ring_budget le_rfl sub]
    simpa only [within_zero,forall_eq] using zero
  obtain ⟨⟨i,j⟩,pos,exactly⟩ := noise_limit out z
  change 0 < (D j - D i)/2 at pos
  exact ⟨i,j,by linarith,fun r hr => (ring_budget hr sub).trans (exactly r)⟩

assert_kernel_only transfer
assert_kernel_only noise_limit
assert_kernel_only ring_limit
end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorOrbit
