import TetraStereo.Gaussian.ColumnIntegralSimple
import TetraStereo.Gaussian.ScalarColumnDistance

/-!
# Graviterra — common coefficients, exact degree and the graph gap

Local independence implies the column inequalities globally. Conversely,
the coefficient graphs of one minimal recurrence are globally old.
The global action need not be simple. In finite degree d the entire law
already follows from compatibility for width one and length d.
-/

noncomputable section
namespace Graviterra.ColumnIntegral

open Set Hat ScalarTerms ScalarTable ScalarIteration MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Family Ω}
  {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {E : Type} [Field E] {B : Subfield E} {c : E} {n : ℕ}
  {f : E →+* AddMonoid.End (Space S)}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
  (keep : Preserves D (f c)) (named : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
  (simple : ∀ᵐ ω ∂μ, SimpleAt (F.old ω) (F.op ω) B c)
include hd cl l hc keep named simple

theorem Compatible.common (a : Compatible μ F D (f c) n) :
    Density D (f c) n ↔ LinearIndependent B (fun i : Fin (n+1) => c ^ i.val) := by
  refine ⟨independent hd l named hc keep,fun h => ?_⟩
  apply a.density hd hc cl l
  filter_upwards [simple] with ω hω using hω.independence.mpr h

theorem Compatible.degree (a : Compatible μ F D (f c) n) (ha : IsAlgebraic B c) :
    Density D (f c) n ↔ n < (minpoly B c).natDegree :=
  ⟨degree_bound hd l named hc keep ha,fun lt =>
    (a.common hd cl l hc keep named simple).mpr (independent_of_lt lt)⟩

theorem Compatible.atom (a : Compatible μ F D (f c) n) (ha : IsAlgebraic B c)
    (e : (minpoly B c).natDegree = n+1) :
    distribution hd cl l hc keep = DegreeLaw.atom n :=
  point_mass hd cl l hc keep named ha e
    ((a.degree hd cl l hc keep named simple ha).mpr (e.symm ▸ Nat.lt_succ_self n))

theorem common_avoidance (read : ∀ n, Compatible μ F D (f c) n) :
    Avoids D (f c) ↔ Transcendental B c := by
  rw [← all_iff hd cl l hc keep]
  exact ⟨fun h ha => fails_by_degree hd l named hc ha (h _),
    fun ht n => ((read n).common hd cl l hc keep named simple).mpr
      (independent_of_transcendental ht _)⟩

theorem common_potential (read : ∀ n, Compatible μ F D (f c) n) (n : ℕ) :
    potential D (f c) n = contribution B c n := by
  by_cases alg : IsAlgebraic B c
  · have pos := degree_bound hd l named hc keep alg (one hd hc)
    obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [← representation hd cl l hc keep,(read d).atom hd cl l hc keep named simple alg e,
      DegreeLaw.point_transform,contribution,if_pos alg,e,Nat.cast_succ,add_sub_add_right_eq_sub]
  rw [contribution,if_neg alg]
  exact (passing hd hc cl l).mp (((read n).common hd cl l hc keep named simple).mpr
    (independent_of_transcendental alg _))

open scoped Classical in
theorem Compatible.distance (a : Compatible μ F D (f c) 1) :
    IsLeast {r : ℝ | ∃ P : Set (Bool → Space S), D.has P ∧
      ScalarTable.dist (ranked S) P (ScalarTerms.graph (f c)) = r}
      (if c ∈ B then 0 else 1) := by
  have e := nearest hd cl l hc keep
  by_cases h : c ∈ B
  · have atom := (named_iff_atom hd cl l hc keep).mp (named ⟨c,h⟩)
    rw [atom] at e
    change IsLeast _ ((1:ℝ) - 1) at e
    rw [sub_self] at e
    rwa [if_pos h]
  have den : Density D (f c) 1 := by
    by_cases alg : IsAlgebraic B c
    · apply (a.degree hd cl l hc keep named simple alg).mpr
      apply (minpoly.two_le_natDegree_iff (isAlgebraic_iff_isIntegral.mp alg)).mpr
      rintro ⟨y,rfl⟩
      exact h y.property
    exact (a.common hd cl l hc keep named simple).mpr (independent_of_transcendental alg _)
  rw [DegreeLaw.mass_zero,representation,(passing hd hc cl l).mp den,sub_zero] at e
  rwa [if_neg h]

#print axioms Compatible.common
#print axioms Compatible.degree
#print axioms Compatible.atom
#print axioms common_avoidance
#print axioms common_potential
#print axioms Compatible.distance

end Graviterra.ColumnIntegral
end
