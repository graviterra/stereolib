import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteMerge

/-! # Every unresolved planar path begins with precisely two perpendicular axes -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

theorem Vanish.pair (h : Vanish A B u) (g : Flat u)
    (a : i ∈ A) (b : j ∈ A) (p : i ≠ j) :
    ∃ v, Vanish A B v ∧ v i = vx ∧ v j = vy ∧ ∀ k, (v k).z = 0 := by
  have e := complete_axes (h.unit i) (h.unit j) (h.first i a j b p)
  exact ⟨coords (u i) (u j) (normal (u i) (u j)) ∘ u,
    h.same (fun _ _ => (e.dot _ _).symm),e.xyz.1,e.xyz.2.1,g i j⟩

theorem Vanish.two (h : Vanish A B u) (g : Flat u) : A.card = 2 := by
  have l : 1 < A.card := by
    by_contra! t
    apply h.no_merge
    intro i a j b p
    exact (p (card_le_one.mp t i a j b)).elim
  by_contra t
  obtain ⟨i,j,k,a,b,c,p,q,s⟩ := two_lt_card_iff.mp (show 2 < A.card by omega)
  obtain ⟨v,e,x,y,r⟩ := h.pair g a b p
  have f := e.first _ a _ c q
  have d := e.first _ b _ c s
  simp only [x,y,vx,vy,inner,one_mul,zero_mul,add_zero,zero_add] at f d
  have t := e.unit k
  simp [inner,f,d,r] at t

theorem Vanish.progress (e : Vanish A B u) : ∃ k, k ∈ B ∧ k ∉ A := by
  by_contra! h
  have t : B ⊆ A := fun i p => h i p
  apply no_equal A u
  refine ⟨e.unit,fun T k => ?_⟩
  rcases k with a|a
  · exact e.zero T (.inl a)
  exact e.zero T (.inr (.inr (t.trans a)))

theorem planar_nonzero {v : Dir} (h : inner v v = 1) (e : v.z = 0) :
    nontrivial v.x v.y := by
  by_contra! t
  simp only [nontrivial,not_or,not_not] at t
  simp [inner,t.1,t.2,e] at h

theorem planar_pin {a b : ℝ} {v : Dir} (ha : a ≠ 0) (h : inner v v = 1)
    (e : v.z = 0) (t : a*v.x+b*v.y = 0) :
    ∃ x, (a^2+b^2)*x^2 = 1 ∧ v = pin a b 0 x 0 := by
  obtain ⟨x,y,_,r⟩ := pinned (c := 0) (b := b) ha h (by linarith)
  rw [r] at e h
  have l : y = 0 := (mul_eq_zero.mp (show a*y = 0 from e)).resolve_left ha
  subst y
  refine ⟨x,?_,r⟩
  simp only [inner,pin] at h
  linarith

assert_kernel_only Vanish.two
assert_kernel_only planar_pin

end
end TetraStereo.Clar.Affinity.Route
