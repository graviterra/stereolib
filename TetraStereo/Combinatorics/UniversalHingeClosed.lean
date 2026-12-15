import TetraStereo.Combinatorics.UniversalHingeAngle
import TetraStereo.Combinatorics.UniversalHingeFixed

/-!
# Exact lifting with all junction positions held fixed

Bridges can share either or both junctions. Their private atoms are
distinct and every measured bend is checked at the actual new atom.
No generic-position hypothesis is imposed on the original sites.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

open UniversalStereo
namespace Linkage
variable {I : Type} [Fintype I] [DecidableEq I]

def Drawing (E : List (Linkage I)) (p : I → V) :=
  Function.Injective p ∧ (∀ e ∈ E, e.a ≠ e.b) ∧
  ∃ xs, List.Forall₂ (Fits p) E xs ∧
    Net.Drawing (xs ++ (completeScene p).sites) (bridgeEdges (E.map (Ends p)) xs)

theorem drawing_iff (E : List (Linkage I)) (p : I → V) :
    Drawing E p ↔ Function.Injective p ∧ ∀ e ∈ E, e.SpanFits p := by
  rw [Drawing]
  apply and_congr_right
  intro inj
  have nd : (completeScene p).sites.Nodup := (Finset.nodup_toList _).map inj
  have aux (proper : ∀ e ∈ E, e.a ≠ e.b) :
      (∃ xs, List.Forall₂ (Arms p) E xs ∧ Net.Drawing (xs ++ (completeScene p).sites)
        (bridgeEdges (E.map (Ends p)) xs)) ↔ ∀ e ∈ E, ‖p e.a-p e.b‖ < 2*(e.radius:ℝ) :=
    equal_bridges_fixed_iff _ nd E (Ends p) (fun e => e.radius) (fun e m =>
      ⟨complete_site p _,complete_site p _,inj.ne (proper e m)⟩)
  constructor
  · rintro ⟨pr,xs,f,d⟩
    have a := (aux pr).mp ⟨xs,List.Forall₂.imp (fun _ _ z => z.1) f,d⟩
    intro e m
    have u := norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne (pr e m)))
    have v := a e m
    obtain ⟨x,_,ok,_⟩ := bridge_member (Ends p) f m
    exact ⟨u,v,(angle_iff e p x (by linarith) ok.1).mp ok.2⟩
  intro f
  have proper (e) (m : e ∈ E) : e.a ≠ e.b := fun eq =>
    sub_ne_zero.mp (norm_pos_iff.mp (f e m).1) (congrArg p eq)
  obtain ⟨xs,a,d⟩ := (aux proper).mpr (fun e m => (f e m).2.1)
  refine ⟨proper,xs,?_,d⟩
  have withSpan : List.Forall₂ (fun e x => SpanFits e p ∧ Arms p e x) E xs :=
    by rw [List.forall₂_and_left]; exact ⟨f,a⟩
  refine List.Forall₂.imp ?_ withSpan
  rintro e x ⟨⟨u,v,b⟩,w⟩
  exact ⟨w,(angle_iff e p x (by linarith) w).mpr b⟩

theorem compile_iff (E : List (Linkage I)) (cs : List (Constraint I)) (p : I → V) :
    Realizes (E.flatMap tests ++ cs) p ↔ p ∈ passes cs ∧ Drawing E p := by
  rw [drawing_iff,Realizes]
  simp only [List.forall_mem_append,List.forall_mem_flatMap]
  have h (e : Linkage I) : (∀ c ∈ tests e, c.Holds p) ↔ SpanFits e p := tests_iff e p
  simp_rw [h]
  unfold passes
  simp only [Set.mem_setOf_eq]
  tauto

assert_kernel_only drawing_iff
assert_kernel_only compile_iff
end Linkage
end
end TetraStereo.Combinatorics.Universal.Hinge
