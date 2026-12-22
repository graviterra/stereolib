import TetraStereo.Gaussian.ScalarSignalLimit
import TetraStereo.Gaussian.ScalarColumnPair

/-!
# Graviterra — the cost of a consecutive test is read off at its own length

For an old constraint on consecutive entries record only the first
entry. The final increment of its history hull equals the reference
score. All longer histories therefore add exactly that same rank.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {U X : Space S →+ Space S}
  {K : Type} [Fintype K] {n : ℕ} {P : Set (Index (n+1) K → Space S)}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (hp : D.has P)

def initial (P : Set (Index (n+1) K → Space S)) : Readout S K := response P prev next first

include hp

theorem presented : Presents D (initial P) :=
  ⟨_,_,inferInstance,inferInstance,_,prev,next,first,hp,rfl⟩

omit [Fintype K] in
theorem inside : hull D (initial P) (n+1) ⊆ P := by
  apply least_hull hp
  rintro T _ _ ⟨v,hv,rfl⟩
  rw [as_column (show v ∈ list T P from hv)]
  exact hv.1

include hd

theorem initial_rank (hx : (ambient S).alg.has (ScalarTerms.graph X)) :
    rank (initial P X) = rank (list X P) := (rank_first hx (hd hp)).symm

include cl
theorem cost_bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    width D (initial P) n + t*increment D (initial P) (n+1) ≤ charge t P := by
  have a := named hd cl (initial P) (n+1)
  have f := select_has (ambient S).alg (prev (J := K) (n := n+1))
  have b := blend_le ht
    (mono (ranks S) (image_has f (hd a)) (image_has f (hd hp)) (image_mono (inside hp)))
    (mono (ranks S) (hd a) (hd hp) (inside hp))
  change charge t (hull D (initial P) (n+1)) ≤ charge t P at b
  rw [charge_eq t (hd a),prefix_eq hd cl] at b
  exact b

variable [Module ℚ (Space S)] (l : WithLinear D ℚ) (hu : Admissible D U)
include l hu

theorem terminal : increment D (initial P) (n+1) = rank (initial P U) := by
  apply le_antisymm _ (marginal_lower hd cl l hu (presented hp) n)
  have a := slice_bound prev next hd hu.graph hu.keep hp
    (named hd cl (initial P) (n+1)) (named hd cl (initial P) n)
    (inside hp) (prefix_eq hd cl).subset (suffix_le hd cl)
  change width D (initial P) (n+1) ≤ width D (initial P) n + rank (list U P) at a
  rw [add_one hd cl,← initial_rank hd hp hu.graph] at a
  exact le_of_add_le_add_left a

theorem exact_cost :
    overhead D U (initial P) = width D (initial P) n - ((n:ℝ)+1)*rank (initial P U) := by
  refine le_antisymm (overhead_le ?_)
    (sub_le_iff_le_add.mpr (spending hd cl l hu (presented hp) n))
  intro j
  have s := supporting (F := initial P) hd cl n j
  rw [terminal hd cl hp l hu] at s
  linarith only [s]

theorem linear_after (j : ℕ) (h : n ≤ j) :
    width D (initial P) j = overhead D U (initial P) + ((j:ℝ)+1)*rank (initial P U) := by
  apply le_antisymm (spending hd cl l hu (presented hp) j)
  rw [exact_cost hd cl hp l hu]
  exact le_sub_iff_add_le.mp (increasing hd cl l hu (presented hp) h)

#print axioms inside
#print axioms cost_bound
#print axioms terminal
#print axioms exact_cost
#print axioms linear_after

end Graviterra.ScalarIteration.Signal
end
