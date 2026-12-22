import TetraStereo.Gaussian.ColumnIntegral

/-!
# Graviterra — when the integrated upper bound is exact

Missing the local optimum by arbitrarily little in mean is both necessary
and sufficient if readable tests are dense. A single old test realizing
the pointwise optimum almost everywhere suffices. If a global maximizer
itself has a reading, equality requires pointwise optimality of that reading.
-/

noncomputable section
namespace Graviterra.ColumnIntegral

open Set Hat ScalarTerms ScalarTable ScalarIteration MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S} {n : ℕ}
  {F : Family Ω} {P : Set (Index n Unit → Space S)} {Q : Section F n} {b : Ω → ℝ}

/-- Simultaneous approximation of the local optima, in mean. -/
def Approaches (μ : Measure Ω) (F : Family Ω) (D : Old (Space S)) (X : Space S →+ Space S)
    (n : ℕ) (b : Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (P : Set (Index n Unit → Space S)) (Q : Section F n),
    D.has P ∧ Reads μ F X P Q ∧ (∫ ω, b ω - value F Q ω ∂μ) < ε

theorem Reads.deficit (r : Reads μ F X P Q) (hb : Integrable b μ) :
    (∫ ω, b ω - value F Q ω ∂μ) = (∫ ω, b ω ∂μ) - gain X P := by
  rw [integral_sub hb r.integrable,r.gain_eq]

theorem Reads.sharp (r : Reads μ F X P Q) (hb : Integrable b μ)
    (local_bound : ∀ᵐ ω ∂μ, ∀ Z : Set (Index n Unit → Space (F.system ω)),
      (F.old ω).has Z → gain (F.op ω) Z ≤ b ω) :
    gain X P = (∫ ω, b ω ∂μ) ↔ ∀ᵐ ω ∂μ, value F Q ω = b ω := by
  constructor
  · intro eq
    have pos : 0 ≤ᵐ[μ] (fun ω => b ω - value F Q ω) := by
      filter_upwards [local_bound,r.named] with ω hω q using sub_nonneg.mpr (hω _ q)
    have e := (integral_eq_zero_iff_of_nonneg_ae pos (hb.sub r.integrable)).mp
      ((r.deficit hb).trans (sub_eq_zero.mpr eq.symm))
    filter_upwards [e] with ω hω using (sub_eq_zero.mp hω).symm
  exact fun e => r.gain_eq.trans (integral_congr_ae e)

theorem exact_test (r : Reads μ F X P Q) (hp : D.has P) (hb : Integrable b μ)
    (e : ∀ᵐ ω ∂μ, value F Q ω = b ω) :
    Approaches μ F D X n b := by
  intro ε hε
  refine ⟨P,Q,hp,r,?_⟩
  rw [r.deficit hb,r.gain_eq,integral_congr_ae (show value F Q =ᵐ[μ] b from e),sub_self]
  exact hε

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
include hd hx cl l

theorem Approaches.lower (att : Approaches μ F D X n b) (hb : Integrable b μ) :
    (∫ ω, b ω ∂μ) ≤ potential D X n := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨_,_,hp,r,e⟩ := att ε hε
  rw [r.deficit hb] at e
  linarith only [e,le_potential hd cl l hx hp]

theorem Compatible.exact_iff (a : Compatible μ F D X n) (hb : Integrable b μ)
    (local_bound : ∀ᵐ ω ∂μ, ∀ Z : Set (Index n Unit → Space (F.system ω)),
      (F.old ω).has Z → gain (F.op ω) Z ≤ b ω) :
    potential D X n = (∫ ω, b ω ∂μ) ↔ Approaches μ F D X n b := by
  refine ⟨?_,fun att => le_antisymm (a.potential_le hd hx cl l hb local_bound)
    (att.lower hd hx cl l hb)⟩
  intro eq ε hε
  obtain ⟨P,hp,e,_⟩ := maximizer hd cl l hx n
  have pos : 0 < (n:ℝ)+1 := by positivity
  obtain ⟨R,hr,d,Q,r⟩ := a P hp _ (div_pos hε pos)
  refine ⟨R,Q,hr,r,?_⟩
  rw [r.deficit hb,← eq,← e]
  exact (gain_error hx (hd hp) (hd hr)).trans_lt
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ pos).mp d))

#print axioms Reads.deficit
#print axioms Reads.sharp
#print axioms exact_test
#print axioms Approaches.lower
#print axioms Compatible.exact_iff

end Graviterra.ColumnIntegral
end
