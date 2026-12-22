import TetraStereo.Gaussian.ScalarColumnDegree
import TetraStereo.Gaussian.ColumnMinimum
import TetraStereo.Gaussian.ColumnInvariant

/-!
# Graviterra — exact degree and sharp observation cost in a simple diagram

The local conditions are unary simplicity and the specified centre.
No assertion of simplicity for the global Gaussian diagram is made.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {E : Type} [Field E] {B : Subfield E} {c : E} {n : ℕ}
  {f : E →+* AddMonoid.End (Space S)} {U : Space S →+ Space S}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ)
  (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
  (keep : Preserves D (f c))
  (hs : ColumnInvariant.Simple D) (cen : ColumnInvariant.Center D f B)
  (named : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))

include hd cl l hc keep hs cen

theorem of_independent (hi : LinearIndependent B (fun i : Fin (n+1) => c ^ i.val)) :
    Density D (f c) n := by
  apply ColumnMinimum.density_preserves hd cl l hc keep n
  intro J _ P hp inv
  exact ColumnInvariant.column hd hs cen hc hi hp inv

theorem avoids_of_transcendental (h : Transcendental B c) : Avoids D (f c) :=
  (all_iff hd cl l hc keep).mp (fun _ => of_independent hd cl l hc keep hs cen
    (independent_of_transcendental h _))

include named
theorem density_iff_independent :
    Density D (f c) n ↔ LinearIndependent B (fun i : Fin (n+1) => c ^ i.val) :=
  ⟨independent hd l named hc keep, of_independent hd cl l hc keep hs cen⟩

theorem degree_iff (ha : IsAlgebraic B c) :
    Density D (f c) n ↔ n < (minpoly B c).natDegree :=
  ⟨degree_bound hd l named hc keep ha,
    fun h => of_independent hd cl l hc keep hs cen (independent_of_lt h)⟩

theorem scalar_avoidance : Avoids D (f c) ↔ Transcendental B c := by
  refine ⟨?_,avoids_of_transcendental hd cl l hc keep hs cen⟩
  intro a ha
  exact fails_by_degree hd l named hc ha ((all_iff hd cl l hc keep).mpr a _)

theorem algebraic_budget (ha : IsAlgebraic B c) (hu : Admissible D U)
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → Space S)}
    (i o : J → I) (k : K → I) (hp : D.has P) :
    ((minpoly B c).natDegree : ℝ) *
      |score (ranked S) P i o k (f c) - score (ranked S) P i o k U| ≤ rank (select i '' P) := by
  have pos : 0 < (minpoly B c).natDegree :=
    (degree_iff hd cl l hc keep hs cen named ha).mp (one hd hc)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have den : Density D (f c) n :=
    (degree_iff hd cl l hc keep hs cen named ha).mpr (by rw [hn]; exact Nat.lt_succ_self _)
  rw [hn,Nat.cast_succ]
  exact budget i o k hd l cl hu hc keep den hp

#print axioms of_independent
#print axioms avoids_of_transcendental
#print axioms density_iff_independent
#print axioms degree_iff
#print axioms scalar_avoidance
#print axioms algebraic_budget

end Graviterra.ScalarIteration
end
