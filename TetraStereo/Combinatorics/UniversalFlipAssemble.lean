import TetraStereo.Combinatorics.UniversalFlipTree
import TetraStereo.Combinatorics.UniversalFlipLift

/-!
# Static and moving reconstruction on a tree of tetrahedra

Unmentioned labels are free. In the path proof they move linearly.
At each graft we replace just the new tip. The old sites move along
their existing path, so the process does not move a shared atom twice.
-/
namespace TetraStereo.Combinatorics.Universal.Flip.Tree

open HexagonStrip Set UniversalStereo.Shape
open scoped unitInterval
noncomputable section

variable {A : Type} {B : List (Block A)}

theorem Built.assemble (tree : Built B) (d : Block A → Table) (agree : Consistent B d)
    (r : Block A → Pose) (localData : ∀ e ∈ B, lengths (r e) = d e)
    (good : ∀ e ∈ B.dropLast, 0 < area (r e)) :
    ∃ p : State A, ∀ e ∈ B, read p e = d e ∧ volume p e = orient (r e) := by
  classical
  induction tree with
  | root e inj =>
    let p := Function.extend e (r e) (fun _ => (0 : V))
    have eq : p ∘ e = r e := by funext i; simp [p,inj.extend_apply]
    refine ⟨p,?_⟩
    simp only [List.mem_singleton,forall_eq,read,volume,eq]
    exact ⟨localData _ (by simp),trivial⟩
  | @graft e B tail g ih =>
    have ne : B ≠ [] := by
      obtain ⟨_,h,_⟩ := g.face
      exact List.ne_nil_of_mem h
    rw [List.dropLast_cons_of_ne_nil ne] at good
    obtain ⟨p,hp⟩ := ih (fun f h k v => agree f (by simp [h]) k (by simp [v]))
      (fun f h => localData f (by simp [h])) (fun f h => good f (by simp [h]))
    refine ⟨paste e (r e) p,?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|h
    · exact g.spec agree (good _ List.mem_cons_self) (localData _ List.mem_cons_self)
        (fun k hk => (hp _ hk).1)
    unfold read volume
    rw [g.old _ _ h]
    exact hp _ h

private theorem base (p q : State A) (e : Block A) (inj : Function.Injective e)
    (same : 0 ≤ volume p e * volume q e) :
    ∃ γ : Path p q, ∀ t, read (γ t) e = blend (read p e) (read q e) t := by
  classical
  obtain ⟨δ,hδ⟩ := lift_segment (p ∘ e) (q ∘ e) same
  let f (t : I) := Function.extend e (δ t)
    (fun i => (1-(t:ℝ)) • p i + (t:ℝ) • q i)
  have eq (t : I) : f t ∘ e = δ t := by funext i; simp [f,inj.extend_apply]
  have cont : Continuous f := by
    apply continuous_pi
    intro i
    by_cases h : ∃ a, e a = i
    · obtain ⟨a,rfl⟩ := h
      simpa only [f,inj.extend_apply,Function.comp_def] using
        (continuous_apply a).comp δ.continuous
    simp only [f,Function.extend_apply' _ _ _ h]
    fun_prop
  have src : f 0 = p := by
    funext i
    by_cases h : ∃ a, e a = i
    · obtain ⟨a,rfl⟩ := h
      exact congrFun ((eq 0).trans δ.source) a
    simp [f,Function.extend_apply' _ _ _ h]
  have tgt : f 1 = q := by
    funext i
    by_cases h : ∃ a, e a = i
    · obtain ⟨a,rfl⟩ := h
      exact congrFun ((eq 1).trans δ.target) a
    simp [f,Function.extend_apply' _ _ _ h]
  refine ⟨⟨⟨f,cont⟩,src,tgt⟩,fun t => ?_⟩
  change lengths (f t ∘ e) = _
  rw [eq]
  exact funext fun i => funext (hδ t i)

theorem Built.lift (tree : Built B) (p q : State A) (hp : Regular B p) (hq : Regular B q)
    (same : Coherent B volume p q) :
    ∃ γ : Path p q, ∀ t, ∀ e ∈ B, read (γ t) e = blend (read p e) (read q e) t := by
  classical
  induction tree with
  | root e inj =>
    obtain ⟨γ,hγ⟩ := base p q e inj (same e (by simp))
    exact ⟨γ,fun t f hf => (List.mem_singleton.mp hf).symm ▸ hγ t⟩
  | @graft e B tail g ih =>
    obtain ⟨a,hp'⟩ := g.regular hp
    obtain ⟨b,hq'⟩ := g.regular hq
    obtain ⟨γ,hγ⟩ := ih hp' hq' (fun f h => same _ (List.mem_cons_of_mem _ h))
    obtain ⟨δ,hδ⟩ := lift_segment (p ∘ e) (q ∘ e) (same e List.mem_cons_self)
    have data (t : I) : lengths (δ t) = blend (read p e) (read q e) t :=
      funext fun i => funext (hδ t i)
    have ap (t : I) : 0 < area (δ t) := area_blend t.property a b (data t)
    let f (t : I) := paste e (δ t) (γ t)
    have src : f 0 = p := by unfold f; rw [δ.source,γ.source,paste_self _ _ a]
    have tgt : f 1 = q := by unfold f; rw [δ.target,γ.target,paste_self _ _ b]
    refine ⟨⟨⟨f,paste_cont e δ.continuous γ.continuous ap⟩,src,tgt⟩,?_⟩
    intro t k hk
    change read (paste e (δ t) (γ t)) k = _
    rcases List.mem_cons.mp hk with rfl|h
    · exact (g.spec (physical_blend _ p q t) (ap t) (data t) (hγ t)).1
    unfold read
    rw [g.old _ _ h]
    exact hγ t _ h

assert_kernel_only Built.assemble
assert_kernel_only Built.lift

end
end TetraStereo.Combinatorics.Universal.Flip.Tree
