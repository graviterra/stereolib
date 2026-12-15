import TetraStereo.Combinatorics.UniversalFlipCone
import TetraStereo.Combinatorics.UniversalFlipCycle

/-!
# Every cycle length, including the closing edge

In the distance-only model the positive spokes of a fan triangulation
are enough. The path keeps them nonzero. No assumption about internal
angles or knot type is implicit. Other pairs of nonadjacent labels
may coincide and segments may cross.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone
open HexagonStrip Set
variable {n : ℕ} {p q : Fin (n+3) → V}

def polygon (l h : Fin (n+3) → ℝ) : Set (Fin (n+3) → V) :=
  {z | ∀ i, ‖z i-z (i+1)‖^2 ∈ Icc (l i) (h i)}

theorem polygon_along (l h : Fin (n+3) → ℝ) : Along (cycle n) (polygon l h) := by
  intro x hx y hy t z hz i
  obtain ⟨e,he,j,k,a,b⟩ := cycle_edges n i
  have eq := congrFun (congrFun (hz e he) j) k
  simp only [dist,blend,a,b] at eq
  rw [eq]
  exact blend_mem (lo := fun _ _ : Unit => l i) (hi := fun _ _ => h i)
    (s := fun _ _ => ‖x i-x (i+1)‖^2) (u := fun _ _ => ‖y i-y (i+1)‖^2)
    (fun _ _ => hx i) (fun _ _ => hy i) t.property () ()

theorem spokes_injective (inj : Function.Injective p) : Spokes (cycle n) p := by
  intro e he eq
  have bad := cycle_inj n e (List.dropLast_subset _ he) (inj eq)
  exact absurd bad (by decide)

theorem polygon_motion {l h : Fin (n+3) → ℝ} (hp : p ∈ polygon l h) (hq : q ∈ polygon l h)
    (a : Spokes (cycle n) p) (b : Spokes (cycle n) q) :
    JoinedIn {z | z ∈ polygon l h ∧ Spokes (cycle n) z} p q :=
  cone_motion (cycle_built n) (polygon_along l h) hp hq a b

theorem any_cycle {l h : Fin (n+3) → ℝ} (hp : p ∈ polygon l h) (hq : q ∈ polygon l h)
    (a : Function.Injective p) (b : Function.Injective q) :
    JoinedIn (polygon l h) p q :=
  (polygon_motion hp hq (spokes_injective a) (spokes_injective b)).mono (fun _ z => z.1)

theorem fixed_lengths (hp : Function.Injective p) (hq : Function.Injective q)
    (eq : ∀ i, ‖p i-p (i+1)‖ = ‖q i-q (i+1)‖) :
    ∃ γ : Path p q, ∀ t i, ‖γ t i-γ t (i+1)‖ = ‖p i-p (i+1)‖ := by
  let r (i : Fin (n+3)) := ‖p i-p (i+1)‖^2
  have a : p ∈ polygon r r := fun i => ⟨le_rfl,le_rfl⟩
  have b : q ∈ polygon r r := fun i => by simp [r,eq i]
  obtain ⟨γ,hγ⟩ := any_cycle a b hp hq
  exact ⟨γ,fun t i => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (le_antisymm (hγ t i).2 (hγ t i).1)⟩

assert_kernel_only polygon_along
assert_kernel_only polygon_motion
assert_kernel_only any_cycle
assert_kernel_only fixed_lengths

end TetraStereo.Combinatorics.Universal.Flip.Cone
