import TetraStereo.Combinatorics.UniversalRingNetworkResult
import TetraStereo.Combinatorics.UniversalRingNetworkEightEmbedBall
import TetraStereo.Combinatorics.UniversalRingNetworkEightSharp

/-!
# Physical placement windows need no symmetry or saturation

For an arbitrary neighbourhood small enough, sandwich its attainable
tables between two balls having the same information. This lets the
decision apply even to a placement window of unknown shape.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex
noncomputable section

variable {I Y : Type} {bond : I → I → Prop} {D E F : Table I} {p : I → V}
  {m : Marking I} {read : Table I → Y} {a b : Perm I}


variable {X Z : Set (Table I)}

theorem OrdinaryIdentifies.mono (h : OrdinaryIdentifies bond p X) (sub : X ⊆ Z) :
    OrdinaryIdentifies bond p Z :=
  fun _ _ u v eq => h _ _ u v (fun _ e _ f => eq _ (sub e) _ (sub f))

theorem JointIdentifies.mono (h : JointIdentifies bond p X) (sub : X ⊆ Z) :
    JointIdentifies bond p Z :=
  fun _ _ u v eq => h _ _ u v (fun R fin r => eq R fin
    (fun _ t => ⟨sub (r t).1,sub (r t).2⟩))

variable [Fintype I]

/-- The small ball can depend on U. The large one is fixed beforehand. -/
theorem sandwich (o : I) (hp : Function.Injective p) {δ : ℝ} (pos : 0 < δ) :
    ∃ W ∈ 𝓝 p, ∀ U ∈ 𝓝 p, U ⊆ W →
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ ∀ b : I → I → Prop,
      ball b p r ⊆ available b p U ∧ available b p U ⊆ ball b p δ := by
  have target : ∀ᶠ q in 𝓝 p, table q ∈ cell (table p) ∩ Metric.ball (table p) δ :=
    (continuous_table.tendsto p).eventually (inter_mem
      ((cell_open _).mem_nhds (center _)) (Metric.ball_mem_nhds _ pos))
  obtain ⟨W,w,all⟩ := eventually_iff_exists_mem.mp target
  refine ⟨W,w,fun U hu sub => ?_⟩
  obtain ⟨ε,hε,eq⟩ := locked_window o hp hu
  refine ⟨min ε δ,lt_min hε pos,min_le_right _ _,fun b => ⟨?_,?_⟩⟩
  · rw [ball,eq b _ (min_le_left _ _)]
    exact inter_subset_left
  rintro _ ⟨q,⟨u,h,inj⟩,rfl⟩
  have e := all q (sub u)
  exact ⟨⟨e.1,⟨q,inj,rfl⟩,h⟩,e.2⟩

/-- One Boolean per observation channel, valid in *every* sufficiently
small neighbourhood of the placement, including irregular ones. -/
theorem placement_decisions [DecidableEq I] (o : I) (sites : List I)
    (bond : I → I → Prop) [DecidableRel bond] (d : I × I → ℚ)
    (full : ∀ i, i ∈ sites) (hd : (fun ij => (d ij : ℝ)) = table p)
    (hp : Function.Injective p) :
    ∃ W ∈ 𝓝 p, ∀ U ∈ 𝓝 p, U ⊆ W →
      (fastOrdinaryCheck sites bond d (localSpectrum sites bond d) = true ↔
        OrdinaryIdentifies bond p (available bond p U)) ∧
      (jointCheck sites bond d (localSpectrum sites bond d) = true ↔
        JointIdentifies bond p (available bond p U)) := by
  obtain ⟨δ,pos,h⟩ := local_decisions sites bond d full hd hp
  obtain ⟨W,w,s⟩ := sandwich o hp pos
  refine ⟨W,w,fun U hu sub => ?_⟩
  obtain ⟨r,hr,le,t⟩ := s U hu sub
  obtain ⟨lo,hi⟩ := t bond
  obtain ⟨small,small'⟩ := h r hr le
  obtain ⟨big,big'⟩ := h δ pos le_rfl
  exact ⟨⟨fun z => (small.mp z).mono lo,fun z => big.mpr (z.mono hi)⟩,
    ⟨fun z => (small'.mp z).mono lo,fun z => big'.mpr (z.mono hi)⟩⟩

assert_kernel_only OrdinaryIdentifies.mono
assert_kernel_only JointIdentifies.mono
assert_kernel_only sandwich
assert_kernel_only placement_decisions

namespace Eight

/-- The strict gain survives any sufficiently small placement window.
Both the placement and every other realization of each tested table
are embedded as straight bars without unintended intersections. -/
theorem embedded_separation :
    ∃ W ∈ 𝓝 base, ∀ U ∈ 𝓝 base, U ⊆ W →
      let X := available Bond base U
      (∀ q : Site → V, table q ∈ X → Embedded q) ∧
      ¬ OrdinaryIdentifies Bond base X ∧
      (∀ E ∈ X, ¬ JointIdentifies Bond base (oneShape E)) ∧
      JointIdentifies Bond base X ∧
      ∃ E ∈ X, ∃ F ∈ X, E ≠ F ∧ ∀ g ∈ candidates Bond base,
        register E F g ⊆ X ×ˢ X ∧
        ∀ m, Marks Bond m → (common m (register E F g) ↔ g ∈ stabilizer m (table base)) := by
  obtain ⟨δ,pos,emb⟩ := embedded_window
  obtain ⟨W,w,sand⟩ := sandwich Site.u base_injective pos
  refine ⟨W,w,fun U hu sub => ?_⟩
  obtain ⟨r,hr,_,t⟩ := sand U hu sub
  obtain ⟨lo,hi⟩ := t Bond
  obtain ⟨E,e,F,f,ne,two⟩ := two_shapes hr
  exact ⟨fun q z => emb q (hi z).2,fun h => (sharp pos).1 (h.mono hi),
    fun E z => one_fails (hi z).1,(sharp hr).2.2.mono lo,
    E,lo e,F,lo f,ne,fun g h => ⟨fun _ z => ⟨lo ((two g h).2.1 z).1,lo ((two g h).2.1 z).2⟩,
    (two g h).2.2⟩⟩

assert_kernel_only embedded_separation

end Eight

end
end TetraStereo.Combinatorics.RingBoundary.Network
