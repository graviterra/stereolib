import TetraStereo.Gaussian.CentralPartitionBinary
import TetraStereo.Gaussian.CentralPartitionDefect
import TetraStereo.Gaussian.ScalarColumnDistance
import TetraStereo.Gaussian.ScalarRealSimple

/-!
# Graviterra — the common coefficient law without disintegration

Two conditions suffice. Invariant unary labels are central summands.
Every central old operator has full mass of agreement with visible
scalars. The second condition is equivalent to approximation by steps.
A separate binary criterion even removes the summand assumption.
Neither route requires pointwise models of the old diagram.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarIteration ScalarTable ScalarChain MeasureTheory
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {E : Type} [Field E] {B : Subfield E} {c : E} {n : ℕ}
  {f : E →+* AddMonoid.End (Space S)}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (lin : WithLinear D ℚ) (split : Events D)
  (named : ∀ b : B, Central D (f b.val))
  (hc : (ambient S).alg.has (ScalarTerms.graph (f c))) (keep : Preserves D (f c))
include hd cl lin
section
include split named

structure ExactColumns (D : Old (Space S)) (f : E →+* AddMonoid.End (Space S))
    (B : Subfield E) (c : E) : Prop where
  density : ∀ {n : ℕ}, LinearIndependent B (fun i : Fin (n+1) => c ^ i.val) →
    Density D (f c) n

theorem numerical_iff : LocalScalars D f B ↔ FullMass (ranked S) D f B :=
  full_iff (ranks S) hd (closed_meets hd cl lin) named split

theorem step_iff : LocalScalars D f B ↔ DenseSteps (ranked S) D f B :=
  approximation_iff (ranks S) hd lin split (closed_meets hd cl lin) named

include hc keep in
theorem LocalScalars.exactColumns (h : LocalScalars D f B) :
    ExactColumns D f B c :=
  ⟨fun {_} => h.density hd cl lin split named hc keep⟩

end

include hc

theorem Directions.exactColumns (h : Directions D f B) (all : ∀ a, Preserves D (f a)) :
    ExactColumns D f B c :=
  ⟨fun {_} => h.density hd hc all cl lin⟩

include named keep

omit cl in
theorem ExactColumns.independent_iff (h : ExactColumns D f B c) :
    Density D (f c) n ↔ LinearIndependent B (fun i : Fin (n+1) => c ^ i.val) :=
  ⟨independent hd lin (fun b => (named b).old) hc keep,
    h.density⟩

omit cl in
theorem ExactColumns.degree_iff (h : ExactColumns D f B c) (alg : IsAlgebraic B c) :
    Density D (f c) n ↔ n < (minpoly B c).natDegree :=
  ⟨degree_bound hd lin (fun b => (named b).old) hc keep alg,
    fun l => h.density (independent_of_lt l)⟩

theorem ExactColumns.avoidance (h : ExactColumns D f B c) :
    Avoids D (f c) ↔ Transcendental B c := by
  rw [← all_iff hd cl lin hc keep]
  exact ⟨fun a alg => fails_by_degree hd lin (fun b => (named b).old) hc alg (a _),
    fun tr _ => h.density (independent_of_transcendental tr _)⟩

theorem ExactColumns.law (h : ExactColumns D f B c) (alg : IsAlgebraic B c) :
    History.law D (f c) hd cl keep = Measure.dirac ((minpoly B c).natDegree : ℝ) ∧
      ∀ R : Space S →+ Space S, Admissible D R →
        ((minpoly B c).natDegree:ℝ) * rate D (f c) = 1 := by
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero
    (minpoly.natDegree_pos (isAlgebraic_iff_isIntegral.mp alg)).ne'
  have den : Density D (f c) d :=
    (h.degree_iff hd lin named hc keep alg).mpr (e.symm ▸ Nat.lt_succ_self d)
  exact ⟨History.algebraic_point hd cl lin hc keep (fun b => (named b).old) alg e den,
    fun _ hu => History.exact_rate hd cl lin hc keep (fun b => (named b).old) alg e den hu⟩

theorem ExactColumns.vanishing (h : ExactColumns D f B c) :
    History.law D (f c) hd cl keep = 0 ↔ Transcendental B c :=
  (History.avoids_iff hd cl lin hc keep).symm.trans (h.avoidance hd cl lin named hc keep)

open scoped Classical in
theorem ExactColumns.distance (h : ExactColumns D f B c) :
    IsLeast {r : ℝ | ∃ P : Set (Bool → Space S), D.has P ∧
      ScalarTable.dist (ranked S) P (ScalarTerms.graph (f c)) = r}
      (if c ∈ B then 0 else 1) := by
  have e := nearest hd cl lin hc keep
  by_cases u : c ∈ B
  · have atom := (named_iff_atom hd cl lin hc keep).mp (named ⟨c,u⟩).old
    rw [atom] at e
    change IsLeast _ ((1:ℝ) - 1) at e
    rw [sub_self] at e
    rwa [if_pos u]
  have den : Density D (f c) 1 := by
    by_cases alg : IsAlgebraic B c
    · apply (h.degree_iff hd lin named hc keep alg).mpr
      apply (minpoly.two_le_natDegree_iff (isAlgebraic_iff_isIntegral.mp alg)).mpr
      rintro ⟨y,rfl⟩
      exact u y.property
    exact h.density (independent_of_transcendental alg _)
  rw [DegreeLaw.mass_zero,representation,(passing hd hc cl lin).mp den,sub_zero] at e
  rwa [if_neg u]

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.numerical_iff
#print axioms Graviterra.CentralPartition.step_iff
#print axioms Graviterra.CentralPartition.LocalScalars.exactColumns
#print axioms Graviterra.CentralPartition.Directions.exactColumns
#print axioms Graviterra.CentralPartition.ExactColumns.degree_iff
#print axioms Graviterra.CentralPartition.ExactColumns.avoidance
#print axioms Graviterra.CentralPartition.ExactColumns.law
#print axioms Graviterra.CentralPartition.ExactColumns.vanishing
#print axioms Graviterra.CentralPartition.ExactColumns.distance
