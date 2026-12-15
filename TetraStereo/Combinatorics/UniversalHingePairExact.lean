import TetraStereo.Combinatorics.UniversalHingePair

/-! # Exact elimination of all equal-arm bridges

For a fixed skew scene, each requested terminal pair is distinct and
already present. Independent strict span bounds are necessary even for
a drawing with only local bends, and suffice for a common skew drawing.
The radius can vary from one bridge to the next. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
variable {I : Type}

theorem bridge_member (ends : I → V × V) {P : I → V → Prop}
    {requests : List I} {xs : List V} (fit : List.Forall₂ P requests xs)
    {i : I} (m : i ∈ requests) :
    ∃ x ∈ xs, P i x ∧ ((ends i).1,x) ∈ bridgeEdges (requests.map ends) xs ∧
      (x,(ends i).2) ∈ bridgeEdges (requests.map ends) xs := by
  induction fit with
  | nil => exact (List.not_mem_nil m).elim
  | @cons j x js ys p _ ih =>
    rcases List.mem_cons.mp m with e|m
    · subst j
      exact ⟨x,List.mem_cons_self ..,p,List.mem_cons_self ..,
        List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    obtain ⟨y,h,hy,u,v⟩ := ih m
    exact ⟨y,List.mem_cons_of_mem _ h,hy,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ u),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ v)⟩

theorem equal_bridges_iff (G : Scene) (h : SkewScene G) (requests : List I)
    (ends : I → V × V) (radius : I → ℝ)
    (ok : ∀ i ∈ requests, (ends i).1 ∈ G.sites ∧ (ends i).2 ∈ G.sites ∧
      (ends i).1 ≠ (ends i).2) :
    (∃ xs : List V, List.Forall₂
      (fun i x => ‖x-(ends i).1‖ = radius i ∧ ‖x-(ends i).2‖ = radius i) requests xs ∧
      Net.Drawing (xs ++ G.sites) (bridgeEdges (requests.map ends) xs ++ G.bars)) ↔
    ∀ i ∈ requests, ‖(ends i).1-(ends i).2‖ < 2*radius i := by
  constructor
  · rintro ⟨xs,fit,d⟩ i m
    obtain ⟨a,_,ab⟩ := ok i m
    obtain ⟨x,mx,⟨u,v⟩,l,r⟩ := bridge_member ends fit m
    have xa : x ≠ (ends i).1 := (List.nodup_append.mp d.1).2.2 _ mx _ a
    have bent : Bent (ends i).1 x (ends i).2 :=
      d.2.1 (Or.inl (List.mem_append_left _ l)) (Or.inl (List.mem_append_left _ r)) ab
    rw [two_mul,← u]
    exact (bent.swap.strict xa).trans_eq (by rw [u,v])
  intro bounds
  obtain ⟨xs,fit,s⟩ := equal_bridges G h requests ends radius (by
    intro i m
    obtain ⟨a,b,ab⟩ := ok i m
    exact ⟨a,b,norm_pos_iff.mpr (sub_ne_zero.mpr ab),bounds i m⟩)
  exact ⟨xs,fit,s.drawing⟩

theorem unit_bridges_iff (sites : List V) (pairs : List (V × V))
    (nd : sites.Nodup) (bent : ∀ {u v w : V}, u ∈ sites → v ∈ sites → w ∈ sites →
      u ≠ v → u ≠ w → v ≠ w → Bent u v w)
    (ok : ∀ e ∈ pairs, e.1 ∈ sites ∧ e.2 ∈ sites ∧ e.1 ≠ e.2) :
    (∃ xs : List V, List.Forall₂ (fun e x => ‖x-e.1‖ = 1 ∧ ‖x-e.2‖ = 1) pairs xs ∧
      Net.Drawing (xs ++ sites) (bridgeEdges pairs xs)) ↔
    ∀ e ∈ pairs, ‖e.1-e.2‖ < 2 := by
  have seed : SkewScene ⟨sites,[]⟩ :=
    ⟨nd,by simp [Scene.Links],bent,by simp [Scene.Links]⟩
  simpa using equal_bridges_iff _ seed pairs id (fun _ => 1) ok

assert_kernel_only bridge_member
assert_kernel_only equal_bridges_iff
assert_kernel_only unit_bridges_iff
end
end TetraStereo.Combinatorics.Universal.Hinge
