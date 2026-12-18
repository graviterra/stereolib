import TetraStereo.Combinatorics.UniversalMolClarHiddenRouteRealRecord
import TetraStereo.Combinatorics.UniversalMolClarHiddenBatchTests

/-! # Exponential cost persists when each fresh copy uses its own restricted protocol -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

/-- Each new copy may use three rounds of real frames or real effects,
three rounds drawn from a Pauli triad, or two unrestricted rounds.
Switches may depend arbitrarily on all preceding measurement outcomes. -/
inductive LimitedTest (v w : Bits I → ℂ) : ℕ → Result → Result → Prop
  | stop (k : ℕ) (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
      LimitedTest v w k ⟨p,0⟩ ⟨p,0⟩
  | random {k : ℕ} {K : Type} [Fintype K] (P : K → ℝ) (p : Distribution P)
      {A B : K → Result} (next : ∀ z, LimitedTest v w k (A z) (B z)) :
      LimitedTest v w k (mix P A 0) (mix P B 0)
  | rows {k : ℕ} {Z : Type} [Fintype Z] (s : Batch.Plan (Sites I) Z) (h : s.Valid)
      {A B : (Sites I → Z) → Result} (next : ∀ z, LimitedTest v w k (A z) (B z)) :
      LimitedTest v w (k+1) (mix (batchTable s v) A 1) (mix (batchTable s w) B 1)
  | effects {k : ℕ} {Z : Type} [Fintype Z] (s : EffectPlan (Sites I) Z) (h : s.Valid)
      {A B : (Sites I → Z) → Result} (next : ∀ z, LimitedTest v w k (A z) (B z)) :
      LimitedTest v w (k+1) (mix (batchRecord s v) A 1) (mix (batchRecord s w) B 1)
  | realRows {k : ℕ} {Z : Type} [Fintype Z] (L : (Sites I → Z) → Sites I → Z → Bra)
      (h : Policy 3 RealFrames L) {A B : (Sites I → Z) → Result}
      (next : ∀ z, LimitedTest v w k (A z) (B z)) :
      LimitedTest v w (k+1) (mix (pathTable L v) A 1) (mix (pathTable L w) B 1)
  | pauli {k : ℕ} (L : Bits I → Sites I → Bool → Bra)
      (h : Policy 3 PauliFrames L) {A B : Bits I → Result}
      (next : ∀ z, LimitedTest v w k (A z) (B z)) :
      LimitedTest v w (k+1) (mix (pathTable L v) A 1) (mix (pathTable L w) B 1)
  | realEffects {k : ℕ} {Z : Type} [Fintype Z]
      (M : (Sites I → Z) → Sites I → Z → Quantum.Obs Bool) (h : Policy 3 RealEffects M)
      {A B : (Sites I → Z) → Result} (next : ∀ z, LimitedTest v w k (A z) (B z)) :
      LimitedTest v w (k+1) (mix (pathRecord M v) A 1) (mix (pathRecord M w) B 1)

theorem LimitedTest.complement (hv : Quantum.energy (Quantum.vector v) = 1)
    (hw : Quantum.energy (Quantum.vector w) = 1) (t : LimitedTest v w k x y) :
    LimitedTest v w k x.flip y.flip := by
  induction t with
  | stop k p lo hi => exact .stop k (1-p) (sub_nonneg.mpr hi) (sub_le_self _ lo)
  | random P p _ ih =>
    rw [flip_mix p,flip_mix p]
    exact .random P p ih
  | rows s h _ ih =>
    rw [flip_mix (batchTable_dist h hv),flip_mix (batchTable_dist h hw)]
    exact .rows s h ih
  | effects s h _ ih =>
    rw [flip_mix (batchRecord_dist h hv),flip_mix (batchRecord_dist h hw)]
    exact .effects s h ih
  | realRows L h _ ih =>
    rw [flip_mix (path_dist h (fun _ a => a.1) hv),flip_mix (path_dist h (fun _ a => a.1) hw)]
    exact .realRows L h ih
  | pauli L h _ ih =>
    rw [flip_mix (path_dist h (fun _ => pauli_unit) hv),
      flip_mix (path_dist h (fun _ => pauli_unit) hw)]
    exact .pauli L h ih
  | realEffects M h _ ih =>
    rw [flip_mix (pathRecord_dist h hv),flip_mix (pathRecord_dist h hw)]
    exact .realEffects M h ih

assert_kernel_only LimitedTest.complement

end
end TetraStereo.Clar.Hidden
