import TetraStereo.Combinatorics.UniversalFlipPivot
import TetraStereo.Combinatorics.UniversalFlipEdgeDomain

/-!
# Positive-edge polygon spaces in three dimensions

The endpoint condition on internal spokes is removed by finitely
many motions preserving all cyclic lengths. In particular the
conclusion allows self-intersections and coincident non-neighbors
at the endpoints as well as in the interior of the path.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone
open HexagonStrip Set
variable {n : ℕ} {p q : Fin (n+3) → V}

private theorem open_list (ne : ∀ i, p i ≠ p (i+1)) (fs : List (Tri (Fin (n+3))))
    (sub : fs ⊆ (cycle n).dropLast) :
    ∃ z, JoinedIn {y | sameEdges p y} p z ∧ ∀ e ∈ fs, z (e 0) ≠ z (e 1) := by
  induction fs with
  | nil => exact ⟨p,JoinedIn.refl (sameEdges.refl _),by simp⟩
  | cons e fs ih =>
    obtain ⟨z,path,hz⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    obtain ⟨first,lo,hi⟩ := cycle_spoke n e (sub List.mem_cons_self)
    by_cases bad : z (e 1) = z 0
    · have eq : sameEdges p z := path.target_mem
      obtain ⟨w,step,diff,keep⟩ := pivot z (e 1) lo hi bad (eq.ne ne)
      refine ⟨w,path.trans (step.mono (fun _ h => eq.trans h)),?_⟩
      intro f hf
      obtain ⟨a,_,_⟩ := cycle_spoke n f (sub hf)
      rw [a]
      rcases List.mem_cons.mp hf with rfl|h
      · exact diff.symm
      have b := hz f h
      rw [a] at b
      exact (keep _ b.symm).symm
    refine ⟨z,path,?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|h
    · rw [first]
      exact Ne.symm bad
    exact hz _ h

theorem open_spokes (ne : ∀ i, p i ≠ p (i+1)) :
    ∃ z, JoinedIn {y | sameEdges p y} p z ∧ Spokes (cycle n) z :=
  open_list ne _ (by exact fun _ h => h)

theorem cyclic_motion {D : Set (Fin (n+3) → ℝ)} (conv : Convex ℝ D)
    (hp : edges p ∈ D) (hq : edges q ∈ D)
    (a : ∀ i, p i ≠ p (i+1)) (b : ∀ i, q i ≠ q (i+1)) :
    JoinedIn {z | edges z ∈ D} p q := by
  obtain ⟨x,l,sx⟩ := open_spokes a
  obtain ⟨y,r,sy⟩ := open_spokes b
  have left : JoinedIn {z | edges z ∈ D} p x :=
    l.mono fun z hz => show edges z ∈ D from (edges_eq hz).symm ▸ hp
  have right : JoinedIn {z | edges z ∈ D} q y :=
    r.mono fun z hz => show edges z ∈ D from (edges_eq hz).symm ▸ hq
  have mid := cone_motion (cycle_built n) (along_edges conv)
    left.target_mem right.target_mem sx sy
  exact left.trans ((mid.mono fun _ hz => hz.1).trans right.symm)

theorem positive_cycle {l h : Fin (n+3) → ℝ} (hl : ∀ i, 0 < l i) :
    JoinedIn (polygon l h) p q ↔ p ∈ polygon l h ∧ q ∈ polygon l h := by
  refine ⟨fun m => ⟨m.source_mem,m.target_mem⟩,fun ok => ?_⟩
  have a := edges_positive hl ok.1
  have b := edges_positive hl ok.2
  rw [polygon_edges] at ok ⊢
  exact cyclic_motion (convex_Icc l h) ok.1 ok.2 a b

theorem fixed_positive (a : ∀ i, p i ≠ p (i+1)) (eq : sameEdges p q) :
    JoinedIn {z | sameEdges p z} p q := by
  have m := cyclic_motion (D := {edges p}) (convex_singleton _) rfl (edges_eq eq) a (eq.ne a)
  apply m.mono
  intro z hz i
  have h : edges z = edges p := hz
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (congrFun h i)

assert_kernel_only open_spokes
assert_kernel_only cyclic_motion
assert_kernel_only positive_cycle
assert_kernel_only fixed_positive

end TetraStereo.Combinatorics.Universal.Flip.Cone
