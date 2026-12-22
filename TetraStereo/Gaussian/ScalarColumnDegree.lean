import TetraStereo.Gaussian.ScalarColumnPolynomial
import TetraStereo.Gaussian.ScalarColumnScores

/-!
# Graviterra — the degree obstruction and its optimal observation

No simplicity or disintegration hypothesis is needed for the upper
bound on admissible lengths. For an algebraic scalar of degree d,
one d-use observation has error one against any avoiding reference.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain Polynomial
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {E : Type} [Field E] {B : Subfield E} {c : E} {n : ℕ}
  {f : E →+* AddMonoid.End (Space S)} {U : Space S →+ Space S}

theorem independent_of_transcendental (h : Transcendental B c) (n : ℕ) :
    LinearIndependent B (fun i : Fin n => c ^ i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  let p : B[X] := ∑ j, g j • X ^ j.val
  have h0 : aeval c p = 0 := by simpa only [p,map_sum,map_smul,map_pow,aeval_X] using hg
  have he : p = 0 := transcendental_iff_injective.mp h (h0.trans (_root_.map_zero _).symm)
  have e := congrArg (fun q : B[X] => q.coeff i.val) he
  simpa [p,coeff_smul,coeff_X_pow,Fin.val_inj] using e

theorem independent_of_lt (lt : n < (minpoly B c).natDegree) :
    LinearIndependent B (fun i : Fin (n+1) => c ^ i.val) :=
  (linearIndependent_pow c).comp (Fin.castLE lt) (Fin.castLE_injective lt)

variable (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
  (named : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
  (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
  (keep : Preserves D (f c))

include l named in
theorem separating (ha : IsAlgebraic B c) (h : Avoids D U) :
    ∃ P : Set (Index (minpoly B c).natDegree Unit → Space S), D.has P ∧
      rank (select prev '' P) = ((minpoly B c).natDegree : ℝ) ∧
      score (ranked S) P prev next first (f c) = 1 ∧
      score (ranked S) P prev next first U = 0 := by
  obtain ⟨b,hb⟩ := min_recurrence ha
  have hp := equation_old (coeffMaps f b) l (fun i => named (b i))
  exact ⟨_,hp,input_rank _,unit_test f hb,zero_test _ h hp⟩

include hd l named hc
theorem fails_by_degree (ha : IsAlgebraic B c) :
    ¬ Density D (f c) (minpoly B c).natDegree := by
  obtain ⟨b,hb⟩ := min_recurrence ha
  have hp := equation_old (coeffMaps f b) l (fun i => named (b i))
  intro den
  have d := den hp
  rw [unit_column f hb hc (hd hp),equation_rank _ (hd hp),mul_one] at d
  exact (lt_add_one _).not_ge d

include keep
theorem degree_bound (ha : IsAlgebraic B c) (h : Density D (f c) n) :
    n < (minpoly B c).natDegree :=
  lt_of_not_ge (fun le => fails_by_degree hd l named hc ha (downward hd hc keep h le))

theorem independent (h : Density D (f c) n) :
    LinearIndependent B (fun i : Fin (n+1) => c ^ i.val) := by
  by_cases a : IsAlgebraic B c
  · exact independent_of_lt (degree_bound hd l named hc keep a h)
  exact independent_of_transcendental a _

#print axioms independent_of_transcendental
#print axioms independent_of_lt
#print axioms separating
#print axioms fails_by_degree
#print axioms degree_bound
#print axioms independent

end Graviterra.ScalarIteration
end
