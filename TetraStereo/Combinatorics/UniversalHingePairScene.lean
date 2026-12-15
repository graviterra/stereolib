import TetraStereo.Combinatorics.UniversalHingeGuard
import TetraStereo.Combinatorics.UniversalHingePose

/-! # Skew actual edges without restrictions on virtual spans

An unmeasured terminal pair need not be an existing edge. Only actual
edges of the drawing have to satisfy the skewness invariant. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {G : Scene} {a b c d x : V}

structure SkewScene (G : Scene) : Prop where
  nd : G.sites.Nodup
  ends : ∀ {a b}, G.Links a b → a ∈ G.sites ∧ b ∈ G.sites ∧ a ≠ b
  bent : ∀ {a b c : V}, a ∈ G.sites → b ∈ G.sites → c ∈ G.sites →
    a ≠ b → a ≠ c → b ≠ c → Bent a b c
  skew : ∀ {a b c d : V}, G.Links a b → G.Links c d → Far a b c d → Skew a b c d

theorem Skew.symm (h : Skew a b c d) : Skew c d a b := by
  intro e
  apply h
  unfold det at e ⊢
  simp only [PiLp.sub_apply] at e ⊢
  linear_combination e

theorem Skew.rev (h : Skew a b c d) : Skew b a c d := by
  intro e
  apply h
  unfold det at e ⊢
  simp only [PiLp.sub_apply] at e ⊢
  linear_combination -e

theorem SkewScene.incident (h : SkewScene G) (e : Net.Incident G.bars a b) :
    a ∈ G.sites ∧ b ∈ G.sites ∧ a ≠ b := by
  rcases e with e|e
  · exact h.ends e
  obtain ⟨u,v,w⟩ := h.ends (a:=b) (b:=a) e
  exact ⟨v,u,w.symm⟩

theorem SkewScene.drawing (h : SkewScene G) : Net.Drawing G.sites G.bars := by
  refine ⟨h.nd,?_,?_,?_⟩
  · intro u v w e f g
    obtain ⟨hu,hv,uv⟩ := h.incident e
    obtain ⟨_,hw,vw⟩ := h.incident f
    exact h.bent hu hv hw uv g vw
  · intro u v w z e f g s t _ _
    exact (h.skew e f g).disjoint s t
  intro u v w e m i j t eq
  obtain ⟨hu,hv,uv⟩ := h.ends (a:=u) (b:=v) e
  exact (h.bent hu hv m uv i.symm j.symm).not_parallel t (by rw [eq,add_sub_cancel_left])

def SkewArm (G : Scene) (a x : V) :=
  ∀ {c d}, G.Links c d → Far a x c d → Skew a x c d

theorem SkewScene.insert (h : SkewScene G) (ha : a ∈ G.sites) (hb : b ∈ G.sites)
    (hx : x ∉ G.sites) (bend : ∀ c ∈ G.sites, ∀ d ∈ G.sites, c ≠ d → Bent c d x)
    (left : SkewArm G a x) (right : SkewArm G b x) : SkewScene (G.insert a b x) := by
  refine ⟨List.nodup_cons.mpr ⟨hx,h.nd⟩,?_,?_,?_⟩
  · intro i j e
    rcases (Scene.insert_links ..).mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|e
    · exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_self ..,fun f => hx (f ▸ ha)⟩
    · exact ⟨List.mem_cons_self ..,List.mem_cons_of_mem _ hb,fun f => hx (f.symm ▸ hb)⟩
    obtain ⟨hi,hj,ne⟩ := h.ends e
    exact ⟨List.mem_cons_of_mem _ hi,List.mem_cons_of_mem _ hj,ne⟩
  · intro i j k hi hj hk ij ik jk
    simp only [Scene.insert_sites,List.mem_cons] at hi hj hk
    rcases hi with rfl|hi
    · exact (bend j (hj.resolve_left ij.symm) k (hk.resolve_left ik.symm) jk).flip.swap
    rcases hj with rfl|hj
    · exact (bend i hi k (hk.resolve_left jk.symm) ik).flip
    rcases hk with rfl|hk
    · exact bend i hi j hj ij
    exact h.bent hi hj hk ij ik jk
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

assert_kernel_only Skew.symm
assert_kernel_only Skew.rev
assert_kernel_only SkewScene.incident
assert_kernel_only SkewScene.drawing
assert_kernel_only SkewScene.insert
end
end TetraStereo.Combinatorics.Universal.Hinge
