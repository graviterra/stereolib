import TetraStereo.Gaussian.ScalarColumnExcess

/-!
# Graviterra — a length-m column test bounds every score error by input rank / m

Kernels can only gain rank compared with the generic action. Projection
subtracts two such gains on nested domains, so the absolute error of the
observed response uses the same single budget.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S} {n : ℕ}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → Space S)}
  (i o : J → I) (k : K → I)

theorem projected (hp : (ambient S).alg.has P) (hx : (ambient S).alg.has (ScalarTerms.graph X)) :
    rank (part (residual i o X) P) = score (ranked S) P i o k X +
      rank (part (residual i o X) (part (select k) P)) := by
  have e : part (select k) (part (residual i o X) P) =
      part (residual i o X) (part (select k) P) := by ext; exact and_right_comm
  have h := nullity (ranks S) (select_has (ambient S).alg k)
    (part_has (graph_residual i o hx) hp)
  rw [e] at h
  exact h

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
  (cl : ScalarGenerated.Closed (ambient S) D) (hu : Admissible D U)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
  (den : Density D X n)
include hd l cl hu hx keep den

theorem kernel_budget (hp : D.has P) :
    0 ≤ rank (part (residual i o X) P) - rank (part (residual i o U) P) ∧
    ((n : ℝ)+1) * (rank (part (residual i o X) P) - rank (part (residual i o U) P)) ≤
      rank (select i '' P) := by
  obtain ⟨Z,hz,hr,det,f⟩ := quotient_formula i o hd l cl hu hp
  obtain ⟨sub,eq⟩ := f X hx keep
  rw [eq]
  refine ⟨sub_nonneg.mpr (mono (ranks S) (hd hz) (agreement_has (hd hr) hx) sub),?_⟩
  exact le_trans (by linarith only [finite_bound hd hr hz det hx keep den])
    (domain_budget i o (hd hp) (hd hz))

theorem budget (hp : D.has P) : ((n : ℝ)+1) *
    |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤ rank (select i '' P) := by
  have hq : D.has (part (select k) P) :=
    D.cap hp (ScalarMatrixRules.map_preimage (select_has D k) (bot_has D))
  obtain ⟨a,b⟩ := kernel_budget i o hd l cl hu hx keep den hp
  obtain ⟨c,d⟩ := kernel_budget i o hd l cl hu hx keep den hq
  rw [projected i o k (hd hp) hx,projected i o k (hd hp) hu.graph] at a b
  have inc : rank (select i '' part (select k) P) ≤ rank (select i '' P) :=
    mono (ranks S) (image_has (select_has (ambient S).alg _) (hd hq))
      (image_has (select_has (ambient S).alg _) (hd hp)) (image_mono (fun _ h => h.1))
  have pos : 0 ≤ (n : ℝ)+1 := by positivity
  have lo := mul_nonneg pos a
  have hi := mul_nonneg pos c
  rw [← abs_of_nonneg pos,← abs_mul]
  exact abs_le.mpr ⟨by linarith only [lo,d,inc],by linarith only [b,hi]⟩

theorem score_bound (hp : D.has P) :
    |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤
      rank (select i '' P) / ((n : ℝ)+1) := by
  rw [le_div_iff₀ (by positivity : 0 < (n : ℝ)+1),mul_comm]
  exact budget i o k hd l cl hu hx keep den hp

#print axioms projected
#print axioms kernel_budget
#print axioms budget
#print axioms score_bound

end Graviterra.ScalarIteration
end
