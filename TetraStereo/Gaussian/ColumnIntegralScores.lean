import TetraStereo.Gaussian.ColumnIntegralCommon
import TetraStereo.Gaussian.ScalarColumnError

/-!
# Graviterra — rank profiles and sharp observation cost after integration

Compatibility at unbounded lengths suffices for the exact generic profile.
In finite degree d, compatibility at length d alone gives the sharp rate
1/d. The matching lower bound comes from the old recurrence, without any
splitting hypothesis on old labels. When degrees vary, the integrated
positive part controls the error for every projected experiment.
-/

noncomputable section
namespace Graviterra.ColumnIntegral

open Set Hat ScalarTerms ScalarTable ScalarIteration MeasureTheory ScalarChain
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Family Ω}
  {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)} {X U : Space S →+ Space S}
  {E : Type} [Field E] {B : Subfield E} {c : E} {n : ℕ}
  {f : E →+* AddMonoid.End (Space S)}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hu : Admissible D U)
include hd cl l hu

theorem Compatible.observation {fields : Ω → Subfield E} {scalars : Ω → E}
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
    (simple : ∀ᵐ ω ∂μ, SimpleAt (F.old ω) (F.op ω) (fields ω) (scalars ω))
    (a : Compatible μ F D X n)
    (hi : Integrable (fun ω => contribution (fields ω) (scalars ω) n) μ)
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → Space S)}
    (i o : J → I) (k : K → I) (hp : D.has P) :
    ((n:ℝ)+1) * |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤
      rank (select i '' P) +
      Fintype.card J * (∫ ω, contribution (fields ω) (scalars ω) n ∂μ) := by
  have b := distribution_error i o k hd cl l hu hx keep n hp
  rw [representation] at b
  exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (a.varying hd hx cl l simple hi) (Nat.cast_nonneg _)))

variable (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
  (keep : Preserves D (f c)) (named : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
  (simple : ∀ᵐ ω ∂μ, SimpleAt (F.old ω) (F.op ω) B c)
include hc keep named simple

theorem profile (read : ∀ N, ∃ n ≥ N, Compatible μ F D (f c) n) :
    Agrees (ranked S) D (f c) U ↔ Transcendental B c := by
  constructor
  · intro h alg
    obtain ⟨P,hp,_,a,b⟩ := separating l named alg hu.avoids
    have e := h hp ScalarIteration.prev ScalarIteration.next ScalarIteration.first
    rw [a,b] at e
    exact one_ne_zero e
  intro tr
  refine ScalarChain.agrees hd cl ?_ hu
  refine ⟨hc,keep,(unbounded_iff hd cl l hc keep).mp ?_⟩
  intro N
  obtain ⟨n,le,a⟩ := read N
  exact ⟨n,le,(a.common hd cl l hc keep named simple).mpr (independent_of_transcendental tr _)⟩

theorem Compatible.sharp_rate (a : Compatible μ F D (f c) n) (ha : IsAlgebraic B c)
    (e : (minpoly B c).natDegree = n+1) :
    ((minpoly B c).natDegree:ℝ) * rate D (f c) = 1 := by
  have den : Density D (f c) n :=
    (a.degree hd cl l hc keep named simple ha).mpr (e.symm ▸ Nat.lt_succ_self n)
  refine le_antisymm ?_ ?_
  · rw [e,Nat.cast_succ]
    exact (integer_rate hd cl l hu hc keep).mp den
  obtain ⟨P,hp,s,u,v⟩ := separating l named ha hu.avoids
  have b := (accuracy hd cl l hu hc keep).2 hp ScalarIteration.prev ScalarIteration.next ScalarIteration.first
  rw [u,v,sub_zero,abs_one,s,mul_comm] at b
  exact b

#print axioms Compatible.observation
#print axioms profile
#print axioms Compatible.sharp_rate

end Graviterra.ColumnIntegral
end
