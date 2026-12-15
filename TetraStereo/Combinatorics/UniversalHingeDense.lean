import TetraStereo.Combinatorics.UniversalHingeFixed
import Mathlib.Topology.List

/-! # Simultaneous strict constraints on all private bridge sites

Hold every junction fixed. Given strict terminal spans, any open set
containing a length-correct placement contains a drawing with the very
same lengths. The open set can couple all bridge positions. To preserve
it, first place the tail in the section through the original head,
then adjust the head in the section through the new tail. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
variable {I : Type}

theorem BarScene.bridges_open {G : Scene} (h : BarScene G) (requests : List I)
    (ends : I → V × V) (radius : I → ℝ)
    (ok : ∀ i ∈ requests, (ends i).1 ∈ G.sites ∧ (ends i).2 ∈ G.sites ∧
      (ends i).1 ≠ (ends i).2)
    (bounds : ∀ i ∈ requests, ‖(ends i).1-(ends i).2‖ < 2*radius i)
    {seed : List V} (fit : List.Forall₂
      (fun i x => ‖x-(ends i).1‖ = radius i ∧ ‖x-(ends i).2‖ = radius i) requests seed)
    {U : Set (List V)} (ho : IsOpen U) (mem : seed ∈ U) :
    ∃ xs ∈ U, List.Forall₂
      (fun i x => ‖x-(ends i).1‖ = radius i ∧ ‖x-(ends i).2‖ = radius i) requests xs ∧
      BarScene ⟨xs ++ G.sites,bridgeEdges (requests.map ends) xs ++ G.bars⟩ := by
  induction fit generalizing U with
  | nil => exact ⟨[],mem,.nil,h⟩
  | @cons i x is xs seed _ ih =>
    have tail : Continuous (fun ys : List V => x :: ys) :=
      List.continuous_cons.comp (continuous_const.prodMk continuous_id)
    obtain ⟨ys,m,aligned,scene⟩ := ih (fun j k => ok j (List.mem_cons_of_mem _ k))
      (fun j k => bounds j (List.mem_cons_of_mem _ k)) (ho.preimage tail) mem
    have head : Continuous (fun y : V => y :: ys) :=
      List.continuous_cons.comp (continuous_id.prodMk continuous_const)
    obtain ⟨a,b,ab⟩ := ok i (List.mem_cons_self ..)
    have d := norm_pos_iff.mpr (sub_ne_zero.mpr ab)
    have f := bounds i (List.mem_cons_self ..)
    have hr : 0 < radius i := by linarith
    have e : radius i < radius i + ‖(ends i).1-(ends i).2‖ := by linarith
    have span : ‖(ends i).1-(ends i).2‖ < radius i + radius i := by linarith
    have ne : (radius i)^2 ≠ (radius i)^2 + ‖(ends i).1-(ends i).2‖^2 := by nlinarith
    obtain ⟨y,accepted,u,v,s⟩ := scene.lift_open (List.mem_append_right _ a)
      (List.mem_append_right _ b) hr hr ab e e span ne ne (ho.preimage head) ⟨x,m,seed⟩
    exact ⟨y::ys,accepted,.cons ⟨u,v⟩ aligned,s⟩

theorem equal_bridges_open_iff (sites : List V) (nd : sites.Nodup) (requests : List I)
    (ends : I → V × V) (radius : I → ℝ)
    (ok : ∀ i ∈ requests, (ends i).1 ∈ sites ∧ (ends i).2 ∈ sites ∧
      (ends i).1 ≠ (ends i).2)
    (U : Set (List V)) (ho : IsOpen U) :
    (∃ xs ∈ U, List.Forall₂
      (fun i x => ‖x-(ends i).1‖ = radius i ∧ ‖x-(ends i).2‖ = radius i) requests xs ∧
      Net.Drawing (xs ++ sites) (bridgeEdges (requests.map ends) xs)) ↔
    (∀ i ∈ requests, ‖(ends i).1-(ends i).2‖ < 2*radius i) ∧
      ∃ xs ∈ U, List.Forall₂
      (fun i x => ‖x-(ends i).1‖ = radius i ∧ ‖x-(ends i).2‖ = radius i) requests xs := by
  constructor
  · rintro ⟨xs,m,fit,d⟩
    exact ⟨(equal_bridges_fixed_iff sites nd requests ends radius ok).mp ⟨xs,fit,d⟩,xs,m,fit⟩
  rintro ⟨bounds,xs,m,fit⟩
  obtain ⟨ys,n,aligned,scene⟩ :=
    (BarScene.empty nd).bridges_open requests ends radius ok bounds fit ho m
  exact ⟨ys,n,aligned,by simpa only [List.append_nil] using scene.drawing⟩

assert_kernel_only BarScene.bridges_open
assert_kernel_only equal_bridges_open_iff
end
end TetraStereo.Combinatorics.Universal.Hinge
