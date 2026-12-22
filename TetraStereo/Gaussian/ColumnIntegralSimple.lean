import TetraStereo.Gaussian.ColumnIntegralAttainment
import TetraStereo.Gaussian.ScalarColumnAtom

/-!
# Graviterra — columns over simple pieces with varying fields

At a point with scalar c and visible subfield B, a column of length n+1
contributes the positive part of n+1 minus the degree. A transcendental
scalar contributes zero. These are bounds on the global optimum, with
equality characterized by simultaneous approximation in mean.
-/

noncomputable section
namespace Graviterra.ColumnIntegral

open Set Hat ScalarTerms ScalarTable ScalarIteration MeasureTheory
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S} {n : ℕ}
  {E : Type} [Field E] {B : Subfield E} {c : E}

/-- Only a condition on one piece. The action and the rational module can
be supplied separately on each good piece, with no measurable choices. -/
structure SimpleAt (D : Old (Space S)) (X : Space S →+ Space S) (B : Subfield E) (c : E) :
    Prop where
  inside : InAmbient (ambient S) D
  closed : ScalarGenerated.Closed (ambient S) D
  rational : ∃ q : Module ℚ (Space S), letI := q; WithLinear D ℚ
  arithmetic : (ambient S).alg.has (ScalarTerms.graph X)
  keep : Preserves D X
  unary : ColumnInvariant.Simple D
  scalar : ∃ f : E →+* AddMonoid.End (Space S), X = f c ∧ ColumnInvariant.Center D f B ∧
    ∀ a : B, D.has (ScalarTerms.graph (f a.val))

open scoped Classical in
def contribution (B : Subfield E) (c : E) (n : ℕ) : ℝ :=
  if IsAlgebraic B c then max ((n:ℝ)+1-((minpoly B c).natDegree:ℝ)) 0 else 0

theorem SimpleAt.independence (h : SimpleAt D X B c) :
    Density D X n ↔ LinearIndependent B (fun i : Fin (n+1) => c ^ i.val) := by
  obtain ⟨q,l⟩ := h.rational
  letI := q
  obtain ⟨f,rfl,cen,named⟩ := h.scalar
  exact density_iff_independent h.inside h.closed l h.arithmetic h.keep h.unary cen named

theorem SimpleAt.formula (h : SimpleAt D X B c) (n : ℕ) :
    potential D X n = contribution B c n := by
  obtain ⟨q,l⟩ := h.rational
  letI := q
  by_cases alg : IsAlgebraic B c
  · obtain ⟨f,rfl,cen,named⟩ := h.scalar
    have pos : 0 < (minpoly B c).natDegree :=
      (degree_iff h.inside h.closed l h.arithmetic h.keep h.unary cen named alg).mp
        (one h.inside h.arithmetic)
    obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [← representation h.inside h.closed l h.arithmetic h.keep,
      simple_atom h.inside h.closed l h.arithmetic h.keep named h.unary cen alg e,
      DegreeLaw.point_transform,contribution,if_pos alg,e,Nat.cast_succ,add_sub_add_right_eq_sub]
  rw [contribution,if_neg alg]
  exact (passing h.inside h.arithmetic h.closed l).mp
    (h.independence.mpr (independent_of_transcendental alg _))

theorem SimpleAt.bound (h : SimpleAt D X B c) (P : Set (Index n Unit → Space S))
    (hp : D.has P) : gain X P ≤ contribution B c n := by
  obtain ⟨q,l⟩ := h.rational
  letI := q
  exact (le_potential h.inside h.closed l h.arithmetic hp).trans_eq (h.formula n)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Family Ω}
  {fields : Ω → Subfield E} {scalars : Ω → E} [Module ℚ (Space S)]
  (hd : InAmbient (ambient S) D) (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (simple : ∀ᵐ ω ∂μ, SimpleAt (F.old ω) (F.op ω) (fields ω) (scalars ω))
include hd hx cl l simple

theorem Compatible.varying (a : Compatible μ F D X n)
    (hi : Integrable (fun ω => contribution (fields ω) (scalars ω) n) μ) :
    potential D X n ≤ ∫ ω, contribution (fields ω) (scalars ω) n ∂μ :=
  a.potential_le hd hx cl l hi (simple.mono (fun _ h => h.bound))

theorem Compatible.varying_exact (a : Compatible μ F D X n)
    (hi : Integrable (fun ω => contribution (fields ω) (scalars ω) n) μ) :
    potential D X n = (∫ ω, contribution (fields ω) (scalars ω) n ∂μ) ↔
      Approaches μ F D X n (fun ω => contribution (fields ω) (scalars ω) n) :=
  a.exact_iff hd hx cl l hi (simple.mono (fun _ h => h.bound))

/-- Even with varying fields and scalars the passing direction only needs
independence almost everywhere. It needs no regularity of the degree function. -/
theorem Compatible.of_independent (a : Compatible μ F D X n)
    (ind : ∀ᵐ ω ∂μ, LinearIndependent (fields ω) (fun i : Fin (n+1) => scalars ω ^ i.val)) :
    Density D X n := by
  apply a.density hd hx cl l
  filter_upwards [simple,ind] with ω hω i using hω.independence.mpr i

#print axioms SimpleAt.independence
#print axioms SimpleAt.formula
#print axioms SimpleAt.bound
#print axioms Compatible.varying
#print axioms Compatible.varying_exact
#print axioms Compatible.of_independent

end Graviterra.ColumnIntegral
end
