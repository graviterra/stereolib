import TetraStereo.Combinatorics.UniversalHingeFixedLift
import TetraStereo.Combinatorics.UniversalHingePairExact

/-! # Exact bridge elimination on arbitrary fixed junctions

With no original bars, distinct junctions suffice. Repeated terminal
pairs, collinear and coplanar junctions, and orthogonal virtual spans
are all allowed. Only the actual bars are subject to the drawing tests.
Because the proof does not perturb any original junction, even closed
or equality constraints solely on their positions are preserved. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
variable {I : Type}

theorem BarScene.bridges {G : Scene} (h : BarScene G) (requests : List I)
    (ends : I → V × V) (radius : I → ℝ)
    (ok : ∀ i ∈ requests, (ends i).1 ∈ G.sites ∧ (ends i).2 ∈ G.sites ∧
      (ends i).1 ≠ (ends i).2)
    (bounds : ∀ i ∈ requests, ‖(ends i).1-(ends i).2‖ < 2*radius i) :
    ∃ xs : List V, List.Forall₂
      (fun i x => ‖x-(ends i).1‖ = radius i ∧ ‖x-(ends i).2‖ = radius i) requests xs ∧
      BarScene ⟨xs ++ G.sites,bridgeEdges (requests.map ends) xs ++ G.bars⟩ := by
  induction requests with
  | nil => exact ⟨[],.nil,h⟩
  | cons i is ih =>
    obtain ⟨xs,fit,s⟩ := ih (fun j m => ok j (List.mem_cons_of_mem _ m))
      (fun j m => bounds j (List.mem_cons_of_mem _ m))
    obtain ⟨a,b,ab⟩ := ok i (List.mem_cons_self ..)
    obtain ⟨x,u,v,scene⟩ := s.equal_lift (List.mem_append_right _ a) (List.mem_append_right _ b)
      (norm_pos_iff.mpr (sub_ne_zero.mpr ab)) (bounds i (List.mem_cons_self ..))
    exact ⟨x::xs,.cons ⟨u,v⟩ fit,scene⟩

theorem BarScene.bridges_iff {G : Scene} (h : BarScene G) (requests : List I)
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
    exact (bent.swap.strict xa).trans_eq (by rw [u,v,two_mul])
  intro bounds
  obtain ⟨xs,fit,s⟩ := h.bridges requests ends radius ok bounds
  exact ⟨xs,fit,s.drawing⟩

theorem equal_bridges_fixed_iff (sites : List V) (nd : sites.Nodup) (requests : List I)
    (ends : I → V × V) (radius : I → ℝ)
    (ok : ∀ i ∈ requests, (ends i).1 ∈ sites ∧ (ends i).2 ∈ sites ∧
      (ends i).1 ≠ (ends i).2) :
    (∃ xs : List V, List.Forall₂
      (fun i x => ‖x-(ends i).1‖ = radius i ∧ ‖x-(ends i).2‖ = radius i) requests xs ∧
      Net.Drawing (xs ++ sites) (bridgeEdges (requests.map ends) xs)) ↔
    ∀ i ∈ requests, ‖(ends i).1-(ends i).2‖ < 2*radius i := by
  simpa only [List.append_nil] using
    (BarScene.empty nd).bridges_iff requests ends radius ok

theorem unit_bridges_fixed (sites : List V) (pairs : List (V × V)) (nd : sites.Nodup)
    (ok : ∀ e ∈ pairs, e.1 ∈ sites ∧ e.2 ∈ sites ∧ 0 < ‖e.1-e.2‖ ∧ ‖e.1-e.2‖ < 2) :
    ∃ xs : List V, List.Forall₂ (fun e x => ‖x-e.1‖ = 1 ∧ ‖x-e.2‖ = 1) pairs xs ∧
      Net.Drawing (xs ++ sites) (bridgeEdges pairs xs) := by
  have fit := equal_bridges_fixed_iff sites nd pairs id (fun _ => 1) (by
    intro e m
    obtain ⟨a,b,d,_⟩ := ok e m
    exact ⟨a,b,sub_ne_zero.mp (norm_pos_iff.mp d)⟩)
  simpa using fit.mpr (by intro e m; simpa using (ok e m).2.2.2)

assert_kernel_only BarScene.bridges
assert_kernel_only BarScene.bridges_iff
assert_kernel_only equal_bridges_fixed_iff
assert_kernel_only unit_bridges_fixed
end
end TetraStereo.Combinatorics.Universal.Hinge
