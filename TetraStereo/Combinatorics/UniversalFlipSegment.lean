import TetraStereo.Combinatorics.UniversalFlipCycleAll

/-!
# Interpolate all squared edge lengths in sync, with endpoint motions

First move at the initial lengths to a suitable placement. Then a
single path realizes the exact affine interpolation at every time.
Finally move at the terminal lengths to the requested endpoint.
Neither the initial nor the final repositioning changes a cyclic length.
-/
namespace TetraStereo.Combinatorics.Universal.Flip.Cone
open HexagonStrip Set
open scoped unitInterval
noncomputable section
variable {n : ℕ} {p q : Fin (n+3) → V}

/-- Pick an orientation for every coned triangle in a single realization
of the initial edge data. The choice is made to match the target signs. -/
private theorem signed_start (sp : Spokes (cycle n) p) (z : Option (Fin (n+3)) → V) :
    ∃ y ∈ augmented (cycle n) {r | edges r = edges p},
      Coherent ((cycle n).map cone) Tree.volume y z := by
  classical
  let R := augmented (cycle n) {r | edges r = edges p}
  have cv : Tree.Along ((cycle n).map cone) R :=
    (along_edges (D := {edges p}) (convex_singleton _)).lift
  obtain ⟨x,_,hx⟩ := free_apex (cycle n).dropLast
    (fun f => p (f 0)) (fun f => p (f 1)) sp 0 0 0
  have mem : add x p ∈ R := add_mem (R := {r | edges r = edges p}) rfl hx
  obtain ⟨y,hy,h⟩ := cv.remark (cycle_built _) (fun _ hz => hz.2) _ mem
    (fun e => decide (0 ≤ Tree.volume z e))
  refine ⟨y,hy,fun e he => ?_⟩
  have mark := (h e he).1
  by_cases side : 0 ≤ Tree.volume z e
  · exact mul_nonneg (by simpa [Marked,side] using mark) side
  exact mul_nonneg_of_nonpos_of_nonpos (by simpa [Marked,side] using mark) (le_of_not_ge side)

private theorem segment_lift (sp : Spokes (cycle n) p) (sq : Spokes (cycle n) q) :
    ∃ r, edges r = edges p ∧ ∃ γ : Path r q,
      ∀ t i, edges (γ t) i = (1-(t:ℝ))*edges p i + (t:ℝ)*edges q i := by
  obtain ⟨x,_,hx⟩ := free_apex (cycle n).dropLast
    (fun f => q (f 0)) (fun f => q (f 1)) sq 0 0 0
  let z := add x q
  have mem : z ∈ augmented (cycle n) {r | edges r = edges q} := add_mem (R := {r | edges r = edges q}) rfl hx
  obtain ⟨y,hy,same⟩ := signed_start sp z
  obtain ⟨γ,hγ⟩ := (cycle_built n).lift y z hy.2 mem.2 same
  have cont : Continuous (fun u : Option (Fin (n+3)) → V => u ∘ some) :=
    continuous_pi fun i => continuous_apply (some i)
  have init : edges (y ∘ some) = edges p := hy.1
  refine ⟨y ∘ some,init,γ.map cont,fun t i => ?_⟩
  obtain ⟨e,he,j,k,a,b⟩ := cycle_edges n i
  have h := congrFun (congrFun (hγ t _ (List.mem_map_of_mem he)) j.succ) k.succ
  simp only [blend,← restrict,dist,a,b] at h
  rw [← init]
  exact h

theorem synchronous (a : ∀ i, p i ≠ p (i+1)) (b : ∀ i, q i ≠ q (i+1)) :
    ∃ r s, JoinedIn {z | sameEdges p z} p r ∧ JoinedIn {z | sameEdges q z} s q ∧
      ∃ γ : Path r s, ∀ t i, edges (γ t) i =
        (1-(t:ℝ))*edges p i + (t:ℝ)*edges q i := by
  obtain ⟨x,l,sx⟩ := open_spokes a
  obtain ⟨y,r,sy⟩ := open_spokes b
  obtain ⟨u,hu,γ,hγ⟩ := segment_lift sx sy
  have left := edges_eq (show sameEdges p x from l.target_mem)
  have right := edges_eq (show sameEdges q y from r.target_mem)
  have eq : sameEdges p u := by
    intro i
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (congrFun (hu.trans left) i)
  refine ⟨u,y,fixed_positive a eq,r.symm,γ,?_⟩
  simpa only [left,right] using hγ

assert_kernel_only synchronous

end
end TetraStereo.Combinatorics.Universal.Flip.Cone
