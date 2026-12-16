import TetraStereo.Combinatorics.HexagonStrip
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Finite depth sets for unsigned vertical differences

Keep a finite set of real levels. Every pair separated by an allowed
step must retain that absolute difference. Pairs may collapse if their
difference was unobserved. Distinct projected sites still label distinct
spatial points. A solution for every such set is equivalent to one for
every finite realizable graph, by pulling back along a realization.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth


variable {K : Type} (d : K → ℝ)

/-- Only upward steps are listed. Either sign is allowed in the image. -/
def Keeps (S : Finset ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (x : ℝ) (k : K), x ∈ S → x + d k ∈ S →
    f (x + d k) - f x = d k ∨ f (x + d k) - f x = -d k

def Palette (P : Finset ℝ) : Prop :=
  ∀ S : Finset ℝ, ∃ f : ℝ → ℝ, Keeps d S f ∧ ∀ x ∈ S, f x ∈ P

def BoundedLevels (n : ℕ) : Prop :=
  ∀ S : Finset ℝ, ∃ f : ℝ → ℝ, Keeps d S f ∧ (S.image f).card ≤ n

theorem Palette.bounded {P : Finset ℝ} (h : Palette d P) : BoundedLevels d P.card := by
  intro S
  obtain ⟨f,hf,hp⟩ := h S
  refine ⟨f,hf,Finset.card_le_card ?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact hp y hy

theorem Keeps.mono {S T : Finset ℝ} {f : ℝ → ℝ} (h : Keeps d T f) (sub : S ⊆ T) :
    Keeps d S f := fun x k hx hy => h x k (sub hx) (sub hy)

assert_kernel_only Palette.bounded
assert_kernel_only Keeps.mono
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

