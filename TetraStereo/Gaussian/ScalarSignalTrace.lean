import TetraStereo.Gaussian.ScalarSignalAccounting

/-!
# Graviterra — a finite rank estimate for the output histories

A history invisible to the readout can be charged at the full generic
kernel rate of the unrecorded part. Subtracting that many dimensions
leaves the generic score at each step and just one input charge.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {P : Set (I → Space S)} (i o : J → I) (k : K → I)

omit [Fintype J] [Fintype K] in
theorem hidden (hp : D.has P) (keep : Preserves D X)
    {v} (h : v ∈ part (residual i o X) (part (select k) P)) (n : ℕ) :
    column X v n ∈ part (select (read k)) (run i o P n) := by
  refine ⟨lift i o hp keep ⟨h.1.1,h.2⟩ _,?_⟩
  funext p
  exact (congrArg (X^[p.1.val]) (congrFun h.1.2 p.2)).trans (iterate_fixed X.map_zero _)

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  [Module ℚ (Space S)] (l : WithLinear D ℚ)
  (hu : Admissible D U) (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (keep : Preserves D X) (hp : D.has P)
include hd hp

omit [Module ℚ (Space S)] in
theorem recorded (n : ℕ) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (keep : Preserves D X) :
    score (ranked S) P i o k X ≤ rank (list X (trace i o k P n)) :=
  History.rank_supported hx (image_has (select_has (ambient S).alg k)
    (part_has (graph_residual i o hx) (hd hp))) (hd (observed i o k hp n))
    fun _ h => mark i o k hp keep h n

include cl l hu

theorem missing (n : ℕ) :
    ((n:ℝ)+1)*rank (part (residual i o U) (part (select k) P)) ≤
      rank (part (select (read k)) (run i o P n)) := by
  have p := available i o hp n
  have f := select_has D (read (n := n) k)
  have z : D.has (part (select (read k)) (run i o P n)) :=
    D.cap p (ScalarMatrixRules.map_preimage f (bot_has D))
  have h := History.rank_supported hu.graph
    (part_has (graph_residual i o hu.graph) (part_has (select_has (ambient S).alg k) (hd hp)))
    (hd z) (fun _ a => hidden i o k hp hu.keep a n)
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)+1)).trans
    ((all_iff hd cl l hu.graph hu.keep).mpr hu.avoids n z)

theorem estimate (n : ℕ) :
    rank (trace i o k P n) ≤ rank (select i '' P) + ((n:ℝ)+1)*score (ranked S) P i o k U := by
  have a := total i o hd hu.graph hu.keep hp n
  have b := missing i o k hd cl l hu hp n
  have e : rank (run i o P n) = rank (trace i o k P n) +
      rank (part (select (read k)) (run i o P n)) :=
    nullity (ranks S) (select_has (ambient S).alg (read k)) (hd (available i o hp n))
  rw [projected i o k (hd hp) hu.graph] at a
  linarith only [a,b,e]

theorem baseline (n : ℕ) :
    ((n:ℝ)+1)*score (ranked S) P i o k U ≤ rank (trace i o k P n) :=
  (mul_le_mul_of_nonneg_left (recorded i o k hd hp n hu.graph hu.keep)
    (by positivity : 0 ≤ (n:ℝ)+1)).trans
    ((all_iff hd cl l hu.graph hu.keep).mpr hu.avoids n (observed i o k hp n))

#print axioms hidden
#print axioms recorded
#print axioms missing
#print axioms estimate
#print axioms baseline

end Graviterra.ScalarIteration.Signal
end
