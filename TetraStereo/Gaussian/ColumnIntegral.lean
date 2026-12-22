import TetraStereo.Gaussian.ScalarColumnWidth
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Graviterra — integration on a dense family of column tests

A restriction of an old test is needed only for that test, up to null sets.
Its rank and the rank of its contact with the column must be calculated
on the same local labels. The measure includes any desired weights.
We use one initial vector, then the width theorem gives every finite width.
-/

noncomputable section
namespace Graviterra.ColumnIntegral

open Set Hat ScalarTerms ScalarTable ScalarIteration MeasureTheory

/-- No common space or common old diagram is required across pieces. -/
structure Family (Ω : Type*) where
  system : Ω → Hat.System
  old : ∀ ω, Old (Space (system ω))
  op : ∀ ω, Space (system ω) →+ Space (system ω)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S} {n : ℕ}
  {F : Family Ω} {P R : Set (Index n Unit → Space S)}

abbrev Section (F : Family Ω) (n : ℕ) :=
  ∀ ω, Set (Index n Unit → Space (F.system ω))

def value (F : Family Ω) (Q : Section F n) (ω : Ω) := gain (F.op ω) (Q ω)

/-- Incidence and both rank identities for a single test. No measurable
structure on the collection of all subspaces is needed. -/
structure Reads (μ : Measure Ω) (F : Family Ω) (X : Space S →+ Space S)
    (P : Set (Index n Unit → Space S)) (Q : Section F n) : Prop where
  named : ∀ᵐ ω ∂μ, (F.old ω).has (Q ω)
  size_int : Integrable (fun ω => rank (Q ω)) μ
  contact_int : Integrable (fun ω => rank (list (F.op ω) (Q ω))) μ
  size : rank P = ∫ ω, rank (Q ω) ∂μ
  contact : rank (list X P) = ∫ ω, rank (list (F.op ω) (Q ω)) ∂μ

variable {Q : Section F n} {b : Ω → ℝ}

theorem Reads.integrable (a : Reads μ F X P Q) : Integrable (value F Q) μ :=
  (a.contact_int.const_mul ((n:ℝ)+1)).sub a.size_int

theorem Reads.gain_eq (a : Reads μ F X P Q) :
    gain X P = ∫ ω, value F Q ω ∂μ := by
  unfold value gain
  rw [integral_sub (a.contact_int.const_mul ((n:ℝ)+1)) a.size_int,integral_const_mul,
    a.size,a.contact]

/-- Tests admitting such a reading need only be dense in this single arity. -/
def Compatible (μ : Measure Ω) (F : Family Ω) (D : Old (Space S)) (X : Space S →+ Space S)
    (n : ℕ) : Prop :=
  ∀ P : Set (Index n Unit → Space S), D.has P → ∀ ε : ℝ, 0 < ε →
    ∃ R : Set (Index n Unit → Space S), D.has R ∧
      ScalarTable.dist (ranked S) P R < ε ∧ ∃ Q, Reads μ F X R Q

theorem of_approximated {A : Old (Space S)}
    (inside : ∀ P : Set (Index n Unit → Space S), A.has P → D.has P)
    (dense : ∀ P : Set (Index n Unit → Space S), D.has P →
      ScalarClosed.Approximated (ranked S) A P)
    (read : ∀ P : Set (Index n Unit → Space S), A.has P → ∃ Q, Reads μ F X P Q) :
    Compatible μ F D X n := by
  intro P hp ε hε
  obtain ⟨R,hr,e⟩ := dense P hp ε hε
  exact ⟨R,inside R hr,e,read R hr⟩

/-- Each old test has gain no greater than the nearby test plus its
length times the symmetric rank distance. -/
theorem gain_error (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hp : (ambient S).alg.has P) (hr : (ambient S).alg.has R) :
    gain X P - gain X R ≤ ((n:ℝ)+1) * ScalarTable.dist (ranked S) P R := by
  let W := list X (univ : Set (Index n Unit → Space S))
  have hw : (ambient S).alg.has W := labeled hx (ambient S).alg.full
  have eq (Z : Set (Index n Unit → Space S)) : Z ∩ W = list X Z := by
    ext v
    exact ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,mem_univ _,e.2⟩⟩
  have h : rank (P ∩ W) - rank (R ∩ W) ≤ rank P - rank (P ∩ R) :=
    intersect_loss (ranks S) hp hr hw
  rw [eq,eq] at h
  have p : rank (P ∩ R) ≤ rank P := mono (ranks S) ((ambient S).alg.cap hp hr) hp inter_subset_left
  have r : rank (P ∩ R) ≤ rank R := mono (ranks S) ((ambient S).alg.cap hp hr) hr inter_subset_right
  change gain X P - gain X R ≤ ((n:ℝ)+1) * (rank P + rank R - 2*rank (P ∩ R))
  unfold gain
  linarith only [p,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ n+1)]

variable (hd : InAmbient (ambient S) D)
  (hx : (ambient S).alg.has (ScalarTerms.graph X))
include hd hx

theorem Compatible.bound (a : Compatible μ F D X n) (hb : Integrable b μ)
    (local_bound : ∀ᵐ ω ∂μ, ∀ Z : Set (Index n Unit → Space (F.system ω)),
      (F.old ω).has Z → gain (F.op ω) Z ≤ b ω)
    (hp : D.has P) : gain X P ≤ ∫ ω, b ω ∂μ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have pos : 0 < (n:ℝ)+1 := by positivity
  obtain ⟨R,hr,e,Q,r⟩ := a P hp _ (div_pos hε pos)
  have h : gain X R ≤ ∫ ω, b ω ∂μ := by
    rw [r.gain_eq]
    apply integral_mono_ae r.integrable hb
    filter_upwards [local_bound,r.named] with ω hω q using hω _ q
  have loss := gain_error hx (hd hp) (hd hr)
  rw [mul_comm] at loss
  linarith only [h,loss,(lt_div_iff₀ pos).mp e]

variable [Module ℚ (Space S)] (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
include cl l

theorem Compatible.potential_le (a : Compatible μ F D X n) (hb : Integrable b μ)
    (local_bound : ∀ᵐ ω ∂μ, ∀ Z : Set (Index n Unit → Space (F.system ω)),
      (F.old ω).has Z → gain (F.op ω) Z ≤ b ω) :
    potential D X n ≤ ∫ ω, b ω ∂μ := by
  obtain ⟨_,hp,e,_⟩ := maximizer hd cl l hx n
  exact e.symm.trans_le (a.bound hd hx hb local_bound hp)

theorem Compatible.density (a : Compatible μ F D X n)
    (den : ∀ᵐ ω ∂μ, Density (F.old ω) (F.op ω) n) :
    Density D X n := by
  apply (single_test hd hx cl l).mpr
  intro P hp
  have h := a.bound hd hx (integrable_zero Ω ℝ μ) (by
    filter_upwards [den] with ω hω
    exact fun _ hz => sub_nonpos.mpr (hω hz)) hp
  rw [integral_zero] at h
  exact sub_nonpos.mp h

#print axioms Reads.gain_eq
#print axioms of_approximated
#print axioms gain_error
#print axioms Compatible.bound
#print axioms Compatible.potential_le
#print axioms Compatible.density

end Graviterra.ColumnIntegral
end
