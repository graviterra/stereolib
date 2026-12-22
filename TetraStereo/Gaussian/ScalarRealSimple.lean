import TetraStereo.Gaussian.ScalarRealPoint

/-!
# Graviterra — a simple component has its ordinary field degree

For a finite algebraic element a successful test at the ordinary
degree suffices for all conclusions. The two unary hypotheses imply
that test. Only the rate formula needs an avoiding reference.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable MeasureTheory ScalarChain

variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {E : Type} [Field E] {B : Subfield E} {c : E} {d : ℕ}
  {f : E →+* AddMonoid.End (Space S)} {U : Space S →+ Space S}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ)
  (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
  (keep : Preserves D (f c))
  (named : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))

include hd cl l hc keep named

theorem algebraic_point (ha : IsAlgebraic B c)
    (e : (minpoly B c).natDegree = d+1) (den : Density D (f c) d) :
    law D (f c) hd cl keep = Measure.dirac ((minpoly B c).natDegree : ℝ) := by
  rw [e,Nat.cast_succ,← point hd cl l hc keep d]
  exact point_mass hd cl l hc keep named ha e den

theorem exact_rate (ha : IsAlgebraic B c)
    (e : (minpoly B c).natDegree = d+1) (den : Density D (f c) d)
    (hu : Admissible D U) :
    ((minpoly B c).natDegree:ℝ) * rate D (f c) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [e,Nat.cast_succ]
    exact (integer_rate hd cl l hu hc keep).mp den
  obtain ⟨P,hp,s,u,v⟩ := separating l named ha hu.avoids
  have a := (accuracy hd cl l hu hc keep).2 hp prev next first
  rw [u,v,sub_zero,abs_one,s,mul_comm] at a
  exact a

variable (hs : ColumnInvariant.Simple D) (cen : ColumnInvariant.Center D f B)
include hs cen

theorem simple_degree (ha : IsAlgebraic B c) :
    law D (f c) hd cl keep = Measure.dirac ((minpoly B c).natDegree : ℝ) ∧
    ∀ R : Space S →+ Space S, Admissible D R →
      ((minpoly B c).natDegree:ℝ) * rate D (f c) = 1 := by
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero
    (minpoly.natDegree_pos (isAlgebraic_iff_isIntegral.mp ha)).ne'
  have den : Density D (f c) d :=
    (degree_iff hd cl l hc keep hs cen named ha).mpr (e.symm ▸ Nat.lt_succ_self d)
  exact ⟨algebraic_point hd cl l hc keep named ha e den,
    fun _ hu => exact_rate hd cl l hc keep named ha e den hu⟩

theorem simple_transcendence :
    law D (f c) hd cl keep = 0 ↔ Transcendental B c :=
  (avoids_iff hd cl l hc keep).symm.trans (scalar_avoidance hd cl l hc keep hs cen named)

#print axioms algebraic_point
#print axioms exact_rate
#print axioms simple_degree
#print axioms simple_transcendence

end Graviterra.ScalarIteration.History
end
