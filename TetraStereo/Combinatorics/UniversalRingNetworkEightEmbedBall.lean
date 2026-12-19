import TetraStereo.Combinatorics.UniversalRingNetworkEightEmbed

/-!
# Uniform embeddedness in measurement space

For any finite set of sites, every placement neighborhood covers a
neighborhood of its complete distance table relative to the realizable
tables. Normalize translation at one site. Candidates now lie in a
compact ball, so all failures of registration have closed image there.

For the braced frame, this gives a genuine table window in which *every*
realizing placement has disjoint bars except at prescribed endpoints.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Filter Topology Set UniversalStereo.Path

theorem registration_window {I : Type} [Fintype I] (o : I) {p : I → V}
    {U : Set (I → V)} (hu : U ∈ 𝓝 p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : I → V, table q ∈ Metric.ball (table p) δ →
      ∃ t ∈ U, table t = table q := by
  obtain ⟨W,w,op,mem⟩ := mem_nhds_iff.mp hu
  let bad : Set (I → V) := {q | ∀ f : Motion, (f ∘ q) ∉ W}
  have closed : IsClosed bad := by
    simp only [bad,Set.setOf_forall]
    apply isClosed_iInter
    intro f
    have ct : Continuous (fun q : I → V => f ∘ q) := continuous_pi fun i =>
      f.continuous.comp (continuous_apply i)
    exact op.isClosed_compl.preimage ct
  let K := Metric.closedBall (0 : I → V) (‖table p‖ + 2) ∩ bad
  have compact : IsCompact K := (isCompact_closedBall _ _).inter_right closed
  have good : table p ∈ (table '' K)ᶜ := by
    rintro ⟨q,h,eq⟩
    obtain ⟨f,e⟩ := (motion_iff (p := q) (q := p)).mp fun i j => congrFun eq (i,j)
    exact h.2 f (show f ∘ q ∈ W from (show f ∘ q = p from funext e).symm ▸ mem)
  obtain ⟨δ,hδ,sub⟩ :=
    Metric.mem_nhds_iff.mp ((compact.image continuous_table).isClosed.isOpen_compl.mem_nhds good)
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  intro q near
  let t := fun i => q i - q o
  have same : table t = table q := by
    funext ⟨i,j⟩
    simp only [table,t,sub_sub_sub_cancel_right]
  have d := lt_min_iff.mp (Metric.mem_ball.mp near)
  have b : t ∈ Metric.closedBall (0 : I → V) (‖table p‖ + 2) := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have v : ‖q i - q o‖ ^ 2 ≤ ‖table q‖ :=
      (le_abs_self _).trans (norm_le_pi_norm (table q) (i,o))
    have u := norm_sub_norm_le (table q) (table p)
    rw [← dist_eq_norm] at u
    change ‖q i - q o‖ ≤ _
    nlinarith only [v,u,d.2,sq_nonneg (‖q i - q o‖ - 1/2)]
  have ok : t ∉ bad := fun h => sub (Metric.mem_ball.mpr d.1) ⟨t,⟨b,h⟩,same⟩
  change ¬∀ f : Motion, f ∘ t ∉ W at ok
  push Not at ok
  obtain ⟨f,c⟩ := ok
  refine ⟨f ∘ t,w c,Eq.trans ?_ same⟩
  funext ⟨i,j⟩
  simp only [table,Function.comp_apply,← dist_eq_norm,f.dist_eq]

/-- On a sufficiently small distance neighborhood, the actual placement
window and the abstract fixed-length family have exactly the same tables.
This applies to an arbitrary graph, whether or not the centre is regular. -/
theorem locked_window {I : Type} [Fintype I] (o : I) {p : I → V} (hp : Function.Injective p)
    {U : Set (I → V)} (hu : U ∈ 𝓝 p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ bond : I → I → Prop, ∀ r : ℝ, r ≤ δ →
      family bond (table p) ∩ Metric.ball (table p) r =
        Flex.available bond p U ∩ Metric.ball (table p) r := by
  have avail : U ∩ {q | Function.Injective q} ∈ 𝓝 p := inter_mem hu (Flex.keep_injective hp)
  obtain ⟨δ,pos,reg⟩ := registration_window o avail
  obtain ⟨ε,epos,sub⟩ := Metric.mem_nhds_iff.mp
    ((Recover.cell_open (table p)).mem_nhds (Recover.center _))
  refine ⟨min δ ε,lt_min pos epos,fun bond r hr => ?_⟩
  ext E
  constructor
  · rintro ⟨⟨_,⟨q,_,rfl⟩,lock⟩,near⟩
    obtain ⟨t,⟨u,inj⟩,e⟩ := reg q (Metric.ball_subset_ball (le_min_iff.mp hr).1 near)
    exact ⟨⟨t,⟨u,fun i j b => (congrFun e (i,j)).trans (lock i j b),inj⟩,e⟩,near⟩
  rintro ⟨⟨q,⟨_,lock,inj⟩,rfl⟩,near⟩
  exact ⟨⟨sub (Metric.ball_subset_ball (le_min_iff.mp hr).2 near),⟨q,inj,rfl⟩,lock⟩,near⟩

assert_kernel_only registration_window
assert_kernel_only locked_window

namespace Eight

theorem Embedded.transport {q t : Site → V} (h : Embedded t) (eq : table t = table q) :
    Embedded q := by
  obtain ⟨R,b,e⟩ := affine_of_sq (p := q) (q := t) (fun i j => congrFun eq.symm (i,j))
  have inj : Function.Injective (fun x => R x + b) :=
    fun _ _ h => R.injective (add_right_cancel h)
  have into {i j : Site} {z : V} (m : z ∈ segment ℝ (q i) (q j)) :
      R z + b ∈ segment ℝ (t i) (t j) := by
    obtain ⟨x,y,hx,hy,one,rfl⟩ := m
    refine ⟨x,y,hx,hy,one,?_⟩
    rw [← e,← e,smul_add,smul_add,map_add,map_smul,map_smul,add_add_add_comm,← add_smul,one,one_smul]
  constructor
  · intro i j qeq
    exact h.1 (by rw [← e,← e,qeq])
  intro i j ij k l kl ne nr z x y
  obtain ⟨x,al,ar,eq'⟩ := h.2 _ _ ij _ _ kl ne nr _ (into x) (into y)
  exact ⟨x,al,ar,inj (eq'.trans (e x).symm)⟩

theorem embedded_window :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Site → V, table q ∈ Metric.ball (table base) δ → Embedded q := by
  obtain ⟨δ,pos,reg⟩ := registration_window Site.u (p := base) (U := {q | Embedded q}) embedded_near
  refine ⟨δ,pos,fun q near => ?_⟩
  obtain ⟨t,h,eq⟩ := reg q near
  exact Embedded.transport h eq

assert_kernel_only Embedded.transport
assert_kernel_only embedded_window

end Eight
end TetraStereo.Combinatorics.RingBoundary.Network
