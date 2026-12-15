import TetraStereo.Combinatorics.UniversalHingeTolerance
import TetraStereo.Combinatorics.UniversalHingeBiclique

/-!
# A positive tolerance cannot be replaced by equality

Nine bridges between two triples already give the obstruction. At zero
tolerance their junction spans must all be equal, which is impossible.
The same graph admits a drawing for every positive rational tolerance.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Tolerance
open HexagonStrip

theorem biclique_positive {I : Type} [Fintype I] [DecidableEq I] {δ : ℚ}
    {E : List (I × I)} (a b : Fin 3 → I)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (cross : ∀ i j, (a i,b j) ∈ E)
    {p : I → V} (h : Linkage.Drawing (E.map (tol δ)) p) : 0 < δ := by
  obtain ⟨inj,fit⟩ := (Linkage.drawing_iff _ _).mp h
  by_contra! bad
  have small : (δ:ℝ) ≤ 0 := by exact_mod_cast bad
  apply biclique_impossible (p ∘ a) (p ∘ b) (8/3) (inj.comp ha) (inj.comp hb)
  intro i j
  have w := fit (tol δ (a i,b j)) (List.mem_map.mpr ⟨_,cross i j,rfl⟩)
  obtain ⟨_,_,l,r⟩ := (span_iff _ _ _).mp w
  simp only [Function.comp_apply]
  linarith only [l,r,small]

abbrev Label := Bool × Fin 3

def biclique : List (Label × Label) :=
  (List.finRange 3).flatMap fun i => (List.finRange 3).map fun j => ((false,i),(true,j))

theorem biclique_mem (i j : Fin 3) : ((false,i),(true,j)) ∈ biclique := by
  simp [biclique]

theorem biclique_coloured : ∃ c : Label → Fin 4, ∀ e ∈ biclique, c e.1 ≠ c e.2 := by
  refine ⟨fun k => if k.1 then 1 else 0,?_⟩
  simp [biclique]

theorem biclique_iff (δ : ℚ) :
    (∃ p, Linkage.Drawing (biclique.map (tol δ)) p) ↔ 0 < δ := by
  constructor
  · rintro ⟨_,d⟩
    exact biclique_positive (fun i => (false,i)) (fun i => (true,i))
      (fun _ _ h => congrArg Prod.snd h) (fun _ _ h => congrArg Prod.snd h) biclique_mem d
  obtain ⟨c,h⟩ := biclique_coloured
  exact four c h

theorem all_four_iff (δ : ℚ) :
    (∀ (I : Type) [Fintype I] [DecidableEq I] (E : List (I × I)) (c : I → Fin 4),
      (∀ e ∈ E, c e.1 ≠ c e.2) → ∃ p, Linkage.Drawing (E.map (tol δ)) p) ↔ 0 < δ := by
  obtain ⟨c,h⟩ := biclique_coloured
  exact ⟨fun all => (biclique_iff δ).mp (all Label biclique c h),
    fun pos _ _ _ _ colour ok => four colour ok pos⟩

assert_kernel_only biclique_positive
assert_kernel_only biclique_mem
assert_kernel_only biclique_coloured
assert_kernel_only biclique_iff
assert_kernel_only all_four_iff
end TetraStereo.Combinatorics.Universal.Hinge.Tolerance
