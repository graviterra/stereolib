import TetraStereo.Gaussian.HatMatrix
import TetraStereo.Gaussian.HatBicommutant
import Mathlib.Algebra.Group.Center
import Mathlib.Algebra.Module.Rat

/-!
# Graviterra — the two arithmetic algebras are mutual commutants

In all rational endomorphisms of the arithmetic function space, the
preservers of every hat and the maps with hat graphs are mutual commutants.
The reverse direction uses stage presentations. Already the lifted sequences
of finite endomorphisms have the entire graph algebra as bicommutant.
-/

noncomputable section
namespace Graviterra.Hat

open Set ScalarTerms

variable (S : System) [Module ℚ (Space S)]

def preservers : Set (Module.End ℚ (Space S)) := {T | EndPreserves (table S) T}

def graphs : Set (Module.End ℚ (Space S)) := {T | Named (graph T)}

def stageLinear (A : Operators S) : Module.End ℚ (Space S) :=
  { liftEnd S A with map_smul' := map_rat_smul (liftEnd S A) }

def lifts : Set (Module.End ℚ (Space S)) := range (stageLinear S)

theorem lifts_subset : lifts S ⊆ graphs S := by
  rintro _ ⟨A,rfl⟩
  exact has_graph S A

theorem preservers_commutant : (preservers S).centralizer = graphs S := by
  ext T
  change _ ↔ Named (graph T)
  rw [← arithmetic_commutant]
  constructor
  · intro h F hf x
    exact LinearMap.congr_fun (h F hf) x
  intro h F hf
  exact LinearMap.ext (h F hf)

theorem lifts_commutant (h : Presented S) : (lifts S).centralizer = preservers S := by
  apply Set.Subset.antisymm
  · intro T hT I _ P hp x hx
    obtain ⟨Q,rfl⟩ := (show Named P from hp)
    refine matrix_preserve h T.toAddMonoidHom ?_ Q x hx
    intro A u
    exact (LinearMap.congr_fun (hT (stageLinear S A) (mem_range_self A)) u).symm
  intro T hT F hf
  have hF := lifts_subset S hf
  rw [← preservers_commutant] at hF
  exact (hF T hT).symm

theorem graphs_commutant (h : Presented S) : (graphs S).centralizer = preservers S := by
  rw [← preservers_commutant,← lifts_commutant S h,centralizer_centralizer_centralizer]

theorem bicommutant (h : Presented S) :
    (preservers S).centralizer.centralizer = preservers S ∧
    (graphs S).centralizer.centralizer = graphs S ∧
    (lifts S).centralizer.centralizer = graphs S := by
  rw [preservers_commutant,graphs_commutant S h,lifts_commutant S h,preservers_commutant]
  exact ⟨rfl,rfl,rfl⟩

#print axioms preservers_commutant
#print axioms lifts_commutant
#print axioms graphs_commutant
#print axioms bicommutant

end Graviterra.Hat
