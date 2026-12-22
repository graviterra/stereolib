import TetraStereo.Gaussian.CentralPartitionTrajectories

/-!
# Graviterra — a cyclic test for every closed old diagram

A failure at length n+2 has a witness in a single trajectory of length
n+1. Its zero class is invariant under every map with an old graph.
The prediction test quantifies over all rational linear endomorphisms
preserving the old diagram. Each such endomorphism killing this one
tuple in the quotient kills its shift there. The test applies before
computing any center.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarTable ScalarChain ScalarIteration ColumnInvariant
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X : Space S →+ Space S} {n : ℕ}

def path (X : Space S →+ Space S) (n : ℕ) (x : Space S) :
    Index n Unit → Space S := fun p => X^[p.1.val] x

def Cyclic (D : Old (Space S)) (X : Space S →+ Space S) (n : ℕ) :=
  ∀ Z : Set (Index n Unit → Space S), D.has Z → Invariant D Z →
    ∀ x, ScalarLocal.Predicts D Z (path X n x) X → path X n x ∈ Z

omit [Module ℚ (Space S)] in
theorem prefix_path {P : Set (Index (n+1) Unit → Space S)} {v} (h : v ∈ list X P) :
    select prev v = path X n (v (0,())) := by
  funext ⟨i,⟨⟩⟩
  exact (congrFun (as_column h) (i.castSucc,())).symm

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (lin : WithLinear D ℚ) (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (keep : Preserves D X)
include hd cl lin hx keep

theorem Cyclic.density (h : Cyclic D X n) : Density D X (n+1) := by
  obtain ⟨P,Z,_,_,_,hz,inv,test,le⟩ := trajectory_rank hd hx cl lin keep n
  have eq : list X P = list X (restrictInput P prev Z) := by
    refine Subset.antisymm ?_ (fun _ a => ⟨a.1.1,a.2⟩)
    intro v hv
    have m := test v hv
    refine ⟨⟨hv.1,?_⟩,hv.2⟩
    change select prev v ∈ Z
    rw [prefix_path hv] at m ⊢
    exact h Z hz inv _ m
  rw [← eq,sub_self,DegreeLaw.cdf] at le
  rw [length_iff hd cl lin hx keep]
  have nonneg := (distribution hd cl lin hx keep).finite_nonneg
  have e := le_antisymm le (Finset.sum_nonneg (fun i _ => nonneg i))
  exact fun i hi => (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => nonneg j)).mp e i (Finset.mem_range.mpr hi)

theorem cyclic_iff : Avoids D X ↔ ∀ n, Cyclic D X n := by
  constructor
  · exact fun a _ _ hz _ _ => ScalarLocal.vanishes hd lin cl hz a
  intro h
  apply (all_iff hd cl lin hx keep).mp
  rintro (_|n)
  · exact one hd hx
  exact (h n).density hd cl lin hx keep

theorem cyclic_witness (bad : ¬ Density D X (n+1)) :
    ∃ (Z : Set (Index n Unit → Space S)) (x : Space S), D.has Z ∧ Invariant D Z ∧
      path X n x ∉ Z ∧ ScalarLocal.Predicts D Z (path X n x) X := by
  have h : ¬ Cyclic D X n := fun a => bad (a.density hd cl lin hx keep)
  unfold Cyclic at h
  push Not at h
  obtain ⟨Z,hz,inv,x,t,nz⟩ := h
  exact ⟨Z,x,hz,inv,nz,t⟩

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Cyclic.density
#print axioms Graviterra.CentralPartition.cyclic_iff
#print axioms Graviterra.CentralPartition.cyclic_witness
