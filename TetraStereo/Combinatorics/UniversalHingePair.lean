import TetraStereo.Combinatorics.UniversalHingePairLift

/-! # Simultaneous two-edge bridges on fixed sites

Requests are a list, so the same pair of terminals can be bridged any
finite number of times. Distinct requests receive distinct new sites.
Only actual edges, never the virtual terminal spans, must be skew to
disjoint edges. No restriction on the angles between spans is used. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def bridgeEdges (pairs : List (V × V)) (xs : List V) :=
  (pairs.zip xs).flatMap fun e => [(e.1.1,e.2),(e.2,e.1.2)]

theorem bridge_family {I : Type} (G : Scene) (h : SkewScene G) (requests : List I)
    (ends : I → V × V) (P : I → V → Prop)
    (step : ∀ i ∈ requests, ∀ H : Scene, G.sites ⊆ H.sites → SkewScene H →
      ∃ x : V, P i x ∧ SkewScene (H.insert (ends i).1 (ends i).2 x)) :
    ∃ xs : List V, List.Forall₂ P requests xs ∧
      SkewScene ⟨xs ++ G.sites, bridgeEdges (requests.map ends) xs ++ G.bars⟩ := by
  induction requests with
  | nil => exact ⟨[],.nil,h⟩
  | cons i is ih =>
    obtain ⟨xs,placed,scene⟩ := ih (fun j m => step j (List.mem_cons_of_mem _ m))
    obtain ⟨x,p,s⟩ := step i (List.mem_cons_self ..) _
      (fun _ m => List.mem_append_right _ m) scene
    exact ⟨x::xs,.cons p placed,s⟩

theorem equal_bridges {I : Type} (G : Scene) (h : SkewScene G) (requests : List I)
    (ends : I → V × V) (radius : I → ℝ)
    (ok : ∀ i ∈ requests, (ends i).1 ∈ G.sites ∧ (ends i).2 ∈ G.sites ∧
      0 < ‖(ends i).1-(ends i).2‖ ∧ ‖(ends i).1-(ends i).2‖ < 2*radius i) :
    ∃ xs : List V, List.Forall₂
      (fun i x => ‖x-(ends i).1‖ = radius i ∧ ‖x-(ends i).2‖ = radius i) requests xs ∧
      SkewScene ⟨xs ++ G.sites, bridgeEdges (requests.map ends) xs ++ G.bars⟩ := by
  apply bridge_family G h requests ends
  intro i m H sub clean
  obtain ⟨a,b,d,f⟩ := ok i m
  obtain ⟨x,u,v,s⟩ := clean.equal_lift (sub a) (sub b) d f
  exact ⟨x,⟨u,v⟩,s⟩

theorem unit_bridges_skew (sites : List V) (pairs : List (V × V))
    (nd : sites.Nodup) (bent : ∀ {u v w : V}, u ∈ sites → v ∈ sites → w ∈ sites →
      u ≠ v → u ≠ w → v ≠ w → Bent u v w)
    (ok : ∀ e ∈ pairs, e.1 ∈ sites ∧ e.2 ∈ sites ∧ 0 < ‖e.1-e.2‖ ∧ ‖e.1-e.2‖ < 2) :
    ∃ xs : List V, List.Forall₂ (fun e x => ‖x-e.1‖ = 1 ∧ ‖x-e.2‖ = 1) pairs xs ∧
      SkewScene ⟨xs ++ sites,bridgeEdges pairs xs⟩ := by
  have seed : SkewScene ⟨sites,[]⟩ :=
    ⟨nd,by simp [Scene.Links],bent,by simp [Scene.Links]⟩
  simpa only [List.map_id,List.append_nil,id_eq] using
    equal_bridges _ seed pairs id (fun _ => 1) (by simpa using ok)

theorem unit_bridges (sites : List V) (pairs : List (V × V))
    (nd : sites.Nodup) (bent : ∀ {u v w : V}, u ∈ sites → v ∈ sites → w ∈ sites →
      u ≠ v → u ≠ w → v ≠ w → Bent u v w)
    (ok : ∀ e ∈ pairs, e.1 ∈ sites ∧ e.2 ∈ sites ∧ 0 < ‖e.1-e.2‖ ∧ ‖e.1-e.2‖ < 2) :
    ∃ xs : List V, List.Forall₂ (fun e x => ‖x-e.1‖ = 1 ∧ ‖x-e.2‖ = 1) pairs xs ∧
      Net.Drawing (xs ++ sites) (bridgeEdges pairs xs) := by
  obtain ⟨xs,fit,s⟩ := unit_bridges_skew sites pairs nd bent ok
  exact ⟨xs,fit,s.drawing⟩

assert_kernel_only bridge_family
assert_kernel_only equal_bridges
assert_kernel_only unit_bridges_skew
assert_kernel_only unit_bridges
end
end TetraStereo.Combinatorics.Universal.Hinge
