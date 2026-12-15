import TetraStereo.Combinatorics.UniversalFlipConeBase
import TetraStereo.Combinatorics.UniversalFlipCompletion

/-!
# Projecting away an unconstrained auxiliary point

Only the three original pair distances in each triangle are read by
the underlying constraints. The extra distances can vary freely.
-/
namespace TetraStereo.Combinatorics.Universal.Flip.Cone
open HexagonStrip Set
variable {A : Type} {B : List (Tri A)} {R : Set (A → V)}

def liftSet (R : Set (A → V)) : Set (Option A → V) := {p | p ∘ some ∈ R}

def augmented (B : List (Tri A)) (R : Set (A → V)) : Set (Option A → V) :=
  {z | z ∈ liftSet R ∧ Tree.Regular (B.map cone) z}

def Spokes (B : List (Tri A)) (p : A → V) : Prop :=
  ∀ e ∈ B.dropLast, p (e 0) ≠ p (e 1)

theorem cone_succ (e : Tri A) (i : Fin 3) : cone e i.succ = some (e i) := by
  fin_cases i <;> rfl

theorem restrict (e : Tri A) (p : Option A → V) (i j : Fin 3) :
    dist (p ∘ some) e i j = Tree.read p (cone e) i.succ j.succ := by
  simp [dist,Tree.read,lengths,cone_succ]

theorem Along.up (conv : Along B R) : Tree.Along (B.map cone) (liftSet R) := by
  intro p hp q hq t z hz
  refine conv _ hp _ hq t (z ∘ some) ?_
  intro e he
  funext i j
  rw [restrict,hz _ (List.mem_map_of_mem he)]
  simp only [blend,restrict]

theorem Along.lift (conv : Along B R) : Tree.Along (B.map cone) (augmented B R) :=
  conv.up.regular

def add (x : V) (p : A → V) : Option A → V
  | none => x
  | some a => p a

theorem cone_eval (x : V) (p : A → V) (e : Tri A) :
    add x p ∘ cone e = ![x,p (e 0),p (e 1),p (e 2)] := by
  funext i
  fin_cases i <;> rfl

theorem add_mem {p : A → V} (hp : p ∈ R) {x : V}
    (good : ∀ e ∈ B.dropLast, 0 < area ![x,p (e 0),p (e 1),p (e 0)]) :
    add x p ∈ augmented B R := by
  refine ⟨hp,?_⟩
  intro f hf
  rw [← List.map_dropLast] at hf
  obtain ⟨e,h,rfl⟩ := List.mem_map.mp hf
  rw [cone_eval]
  exact good e h

theorem descend {x y : V} {p q : A → V}
    (path : JoinedIn (augmented B R) (add x p) (add y q)) : JoinedIn R p q := by
  have cont : Continuous (fun z : Option A → V => z ∘ some) :=
    continuous_pi fun i => continuous_apply (some i)
  exact (path.map cont).mono (by rintro _ ⟨z,hz,rfl⟩; exact hz.1)

assert_kernel_only Along.lift
assert_kernel_only add_mem
assert_kernel_only descend
end TetraStereo.Combinatorics.Universal.Flip.Cone
