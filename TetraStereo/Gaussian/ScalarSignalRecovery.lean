import TetraStereo.Gaussian.ScalarSignalExact
import TetraStereo.Gaussian.ScalarRealMaximum

/-!
# Graviterra — the full real profile is the optimal intrinsic readout gain

The set of admissible experiments and their costs do not depend on q.
At every real q ≥ 1 the best net gain is attained by reading the first
entry of an old constraint on consecutive entries.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {U X : Space S →+ Space S}
  {K : Type} [Fintype K] {n : ℕ} {t q : ℝ} {P : Set (Index (n+1) K → Space S)}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  [Module ℚ (Space S)] (l : WithLinear D ℚ) (hu : Admissible D U)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)

def net (D : Old (Space S)) (U X : Space S →+ Space S) (F : Readout S K) (q : ℝ) :=
  q * (rank (F X) - rank (F U)) - overhead D U F

include hd cl l hu hx

theorem dominates (hp : D.has P) (ht : t ∈ Icc (0:ℝ) 1) :
    profit X t P ≤ net D U X (initial P) ((n:ℝ)+1+t) := by
  have a := cost_bound hd cl hp t ht
  rw [terminal hd cl hp l hu] at a
  rw [profit,net,initial_rank hd hp hx,exact_cost hd cl hp l hu]
  linarith only [a]

include keep

theorem tight (n : ℕ) (ht : t ∈ Icc (0:ℝ) 1) (K : Type) [Fintype K] :
    ∃ P : Set (Index (n+1) K → Space S), D.has P ∧
      net D U X (initial P) ((n:ℝ)+1+t) = Fintype.card K * History.curve D X ((n:ℝ)+1+t) := by
  obtain ⟨P,hp,e⟩ := (History.optimal_width hd cl l hx keep ht n K).1
  have hq : 1 ≤ (n:ℝ)+1+t := by linarith only [ht.1,Nat.cast_nonneg (α := ℝ) n]
  refine ⟨P,hp,le_antisymm ?_ (e.symm.trans_le (dominates hd cl l hu hx hp ht))⟩
  unfold net
  rw [sub_le_iff_le_add,add_comm (_ * _)]
  exact intrinsic_bound hd cl l hu (presented hp) hx keep hq

theorem recovery (hq : 1 ≤ q) (K : Type) [Fintype K] :
    IsGreatest {z : ℝ | ∃ F : Readout S K, Presents D F ∧ net D U X F q = z}
      (Fintype.card K * History.curve D X q) := by
  constructor
  · obtain ⟨n,t,ht,rfl⟩ := History.split_length hq
    obtain ⟨P,hp,e⟩ := tight hd cl l hu hx keep n ht K
    exact ⟨initial P,presented hp,e⟩
  rintro _ ⟨F,hF,rfl⟩
  rw [net,sub_le_iff_le_add,add_comm (_ * _)]
  exact intrinsic_bound hd cl l hu hF hx keep hq

theorem unary (hq : 1 ≤ q) :
    IsGreatest {z : ℝ | ∃ F : Readout S Unit, Presents D F ∧ net D U X F q = z}
      (History.curve D X q) := by
  simpa using recovery hd cl l hu hx keep hq Unit

theorem exact_cutoff (hq : 1 ≤ q) :
    (∀ F : Readout S Unit, Presents D F → q * (rank (F X) - rank (F U)) ≤ overhead D U F)
      ↔ q * rate D X ≤ 1 := by
  rw [← History.cutoff hd cl hx keep l hu]
  obtain ⟨⟨F,hF,e⟩,b⟩ := unary hd cl l hu hx keep hq
  refine ⟨fun h => le_antisymm (e ▸ sub_nonpos.mpr (h F hF))
    (History.curve_nonneg hd cl keep _),?_⟩
  intro h G hG
  exact sub_nonpos.mp ((b ⟨G,hG,rfl⟩).trans_eq h)

#print axioms dominates
#print axioms tight
#print axioms recovery
#print axioms unary
#print axioms exact_cutoff

end Graviterra.ScalarIteration.Signal
end
