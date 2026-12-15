import TetraStereo.Combinatorics.UniversalHingePairScene

/-! # An invariant allowing collinear junctions

No third site lies on the line of an actual bar. Triples of sites
containing no bar may be collinear. In particular a list of distinct
junctions with no measured bars satisfies the invariant automatically. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {G : Scene} {a b c d x : V}

structure BarScene (G : Scene) : Prop where
  nd : G.sites.Nodup
  bar : ∀ {u v}, G.Links u v → u ∈ G.sites ∧ v ∈ G.sites ∧ u ≠ v ∧
    ∀ w ∈ G.sites, w ≠ u → w ≠ v → Bent w u v
  skew : ∀ {u v w z : V}, G.Links u v → G.Links w z → Far u v w z → Skew u v w z

theorem BarScene.empty {sites : List V} (nd : sites.Nodup) : BarScene ⟨sites,[]⟩ :=
  ⟨nd,by simp [Scene.Links],by simp [Scene.Links]⟩

theorem BarScene.incident (h : BarScene G) (e : Net.Incident G.bars a b) :
    a ∈ G.sites ∧ b ∈ G.sites ∧ a ≠ b ∧
      ∀ w ∈ G.sites, w ≠ a → w ≠ b → Bent w a b := by
  rcases e with e|e
  · exact h.bar e
  obtain ⟨u,v,w,f⟩ := h.bar (u:=b) (v:=a) e
  exact ⟨v,u,w.symm,fun i m j k => (f i m k j).flip⟩

theorem BarScene.drawing (h : BarScene G) : Net.Drawing G.sites G.bars := by
  refine ⟨h.nd,?_,?_,?_⟩
  · intro u v w e f g
    obtain ⟨hu,_,uv,_⟩ := h.incident e
    exact (h.incident f).2.2.2 u hu uv g
  · intro u v w z e f g s t _ _
    exact (h.skew e f g).disjoint s t
  intro u v w e m i j t eq
  have bend := (h.bar (u:=u) (v:=v) e).2.2.2 w m i j
  exact bend.swap.flip.not_parallel t (by rw [eq,add_sub_cancel_left])

theorem BarScene.insert (h : BarScene G) (ha : a ∈ G.sites) (hb : b ∈ G.sites)
    (hx : x ∉ G.sites) (bend : ∀ c ∈ G.sites, ∀ d ∈ G.sites, c ≠ d → Bent c d x)
    (left : SkewArm G a x) (right : SkewArm G b x) : BarScene (G.insert a b x) := by
  refine ⟨List.nodup_cons.mpr ⟨hx,h.nd⟩,?_,?_⟩
  · intro i j link
    simp only [Scene.insert_sites,List.mem_cons]
    rcases (Scene.insert_links ..).mp link with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|e
    · exact ⟨Or.inr ha,Or.inl rfl,fun t => hx (t ▸ ha),
        fun w m u v => bend w (m.resolve_left v) i ha u⟩
    · exact ⟨Or.inl rfl,Or.inr hb,fun t => hx (t.symm ▸ hb),
        fun w m u v => (bend w (m.resolve_left u) j hb v).flip⟩
    obtain ⟨hi,hj,ij,f⟩ := h.bar e
    refine ⟨Or.inr hi,Or.inr hj,ij,?_⟩
    rintro w (rfl|m) u v
    · exact (bend i hi j hj ij).flip.swap
    exact f w m u v
  intro i j k l e0 f0 far
  rcases (Scene.insert_links ..).mp e0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|e <;>
    rcases (Scene.insert_links ..).mp f0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|f
  · exact (far.1 rfl).elim
  · exact (far.2.2.1 rfl).elim
  · exact left f far
  · exact (far.2.1 rfl).elim
  · exact (far.1 rfl).elim
  · exact (right f far.rev).rev
  · exact (left e far.symm).symm
  · exact (right e far.symm.rev).rev.symm
  · exact h.skew e f far

assert_kernel_only BarScene.empty
assert_kernel_only BarScene.incident
assert_kernel_only BarScene.drawing
assert_kernel_only BarScene.insert
end
end TetraStereo.Combinatorics.Universal.Hinge
