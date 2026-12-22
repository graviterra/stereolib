import TetraStereo.Gaussian.ShearDecay
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div

/-!
# Graviterra — every fixed nonzero polynomial in the shear has full limiting rank

Factor P at 1. The power of X − 1 costs at most its multiplicity times the
one-step defect. For a remaining factor Q with Q(1) nonzero, triangularity
costs at most log |Q(1)| per coordinate. Both deficits vanish after normalization.
-/

noncomputable section
namespace Graviterra.Shear
open Polynomial Filter Topology

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

theorem eval_diag (A : AddMonoid.End V) (B : AddMonoid.End W) (p : ℤ[X]) :
    aeval (diag A B) p = diag (aeval A p) (aeval B p) := by
  induction p using Polynomial.induction_on with
  | C c => rw [aeval_C, aeval_C, aeval_C]; rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]; rfl
  | monomial k c ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, map_mul _ _ X, ih, aeval_X, aeval_X, aeval_X]
    rfl

theorem eval_pair (A D : AddMonoid.End V) (p : ℤ[X]) :
    ∃ E, aeval (pair A D) p = pair (aeval A p) E := by
  induction p using Polynomial.induction_on with
  | C c =>
    refine ⟨0, ?_⟩
    rw [aeval_C, aeval_C]
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    exact (add_zero _).symm
  | add p q hp hq =>
    obtain ⟨C, hC⟩ := hp
    obtain ⟨D, hD⟩ := hq
    refine ⟨C + D, ?_⟩
    rw [map_add, map_add, hC, hD]
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    exact add_add_add_comm _ _ _ _
  | monomial k c ih =>
    obtain ⟨E, hE⟩ := ih
    let B := aeval A (C c * X^k)
    refine ⟨B * D + E * A, ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, hE, aeval_X, aeval_X]
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    change B (A z.2 + D z.1) + E (A z.1) = B (A z.2) + (B (D z.1) + E (A z.1))
    rw [map_add, add_assoc]

theorem eval_slot_le [Finite V] (A : AddMonoid.End V) (p : ℤ[X]) :
    null (aeval (slot A) p) ≤ null (aeval A p)^8 := by
  obtain ⟨E, h⟩ := eval_pair A (2 • A) p
  simp only [slot, half, plane, eval_diag, null_diag, h]
  have hq := Nat.mul_le_mul_left (null (aeval A p) * null (aeval A p)) (null_pair_le (aeval A p) E)
  refine (Nat.mul_le_mul hq hq).trans_eq ?_
  ring

theorem integer_torsion [Finite V] [IsAddCyclic V] {a : ℤ} (ha : a ≠ 0) :
    null (a : AddMonoid.End V) ≤ a.natAbs := by
  have h := cyclic_torsion (V := V) (Int.natAbs_pos.mpr ha)
  let f : (a : AddMonoid.End V).ker → (a.natAbs : AddMonoid.End V).ker := fun z =>
    ⟨z, by
      change a.natAbs • z.val = 0
      rw [← natCast_zsmul]
      have h0 : a • z.val = 0 := z.property
      rcases Int.natAbs_eq a with h | h
      · rw [← h]; exact h0
      · have h1 : -(a.natAbs : ℤ) • z.val = 0 :=
          (congrArg (fun n : ℤ => n • z.val) h.symm).trans h0
        rwa [neg_smul, neg_eq_zero] at h1⟩
  exact (Nat.card_le_card_of_injective f fun _ _ e =>
    Subtype.ext (congrArg (fun z : (a.natAbs : AddMonoid.End V).ker => z.val) e)).trans h

theorem triangular_bound (N m : ℕ) {p : ℤ[X]} (hp : p.eval 1 ≠ 0) :
    null (aeval (U N m) p) ≤ (p.eval 1).natAbs ^ (8^m) := by
  induction m with
  | zero =>
    change null (aeval (1 : AddMonoid.End (ZMod (2^N))) p) ≤ _
    have h := aeval_algebraMap_apply_eq_algebraMap_eval
      (A := AddMonoid.End (ZMod (2^N))) (1 : ℤ) p
    rw [map_one] at h
    rw [h, pow_zero, pow_one]
    exact integer_torsion hp
  | succ m ih =>
    rw [pow_succ 8 m, pow_mul]
    exact (eval_slot_le (U N m) p).trans (Nat.pow_le_pow_left ih 8)

/-- The finite estimate keeps the multiplicity at 1 and the exact integer
whose logarithm controls the residual loss. -/
theorem polynomial_count (N m j : ℕ) {p : ℤ[X]} (hp : p.eval 1 ≠ 0) :
    null (aeval (U N m) ((X - 1)^j * p)) ≤
      null (U N m - 1)^j * (p.eval 1).natAbs^(8^m) := by
  rw [map_mul, map_pow, map_sub, aeval_X, map_one]
  exact (null_mul_le _ _).trans (Nat.mul_le_mul (null_pow_le _ _) (triangular_bound N m hp))

theorem polynomial_estimate (N m j : ℕ) {p : ℤ[X]} (hp : p.eval 1 ≠ 0) :
    defect (aeval (U N m) ((X - 1)^j * p)) ≤
      j * defect (U N m - 1) + Real.log (p.eval 1).natAbs / (N * Real.log 2) := by
  have hpos := null_pos (U N m - 1)
  have hp' := Int.natAbs_pos.mpr hp
  have h := Real.log_le_log (Nat.cast_pos.mpr (null_pos _))
    (Nat.cast_le.mpr (polynomial_count N m j hp) : (_ : ℝ) ≤ _)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_pow, Nat.cast_ofNat] at h
  unfold defect
  apply (div_le_div_of_nonneg_right h (Real.log_natCast_nonneg _)).trans_eq
  rw [add_div, mul_div_assoc, log_card_stage, mul_div_mul_left _ _ (by positivity)]
  rfl

/-- No relative growth condition on the modulus depth and the slot count. -/
theorem polynomial_tendsto {ι : Type*} {l : Filter ι} {N m : ι → ℕ}
    (hN : Tendsto N l atTop) (hm : Tendsto m l atTop) {p : ℤ[X]} (hp : p ≠ 0) :
    Tendsto (fun i => defect (aeval (U (N i) (m i)) p)) l (𝓝 0) := by
  obtain ⟨q, he, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 1
  rw [C_1] at he
  have hq' : q.eval 1 ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  let j := p.rootMultiplicity 1
  have h₁ : Tendsto (fun i => defect (U (N i) (m i) - 1)) l (𝓝 0) := by
    simpa only [Int.cast_one] using shift_tendsto hN hm (fun _ => 1)
  have limN : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have h₂ : Tendsto (fun i => Real.log (q.eval 1).natAbs / (N i * Real.log 2)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (limN.atTop_mul_const (Real.log_pos one_lt_two))
  have bound (i : ι) : defect (aeval (U (N i) (m i)) p) ≤
      j * defect (U (N i) (m i) - 1) + Real.log (q.eval 1).natAbs / (N i * Real.log 2) := by
    rw [he]
    exact polynomial_estimate (N i) (m i) j hq'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero, add_zero] using (h₁.const_mul (j : ℝ)).add h₂)
    (fun _ => defect_nonneg _) bound

#print axioms eval_slot_le
#print axioms triangular_bound
#print axioms polynomial_count
#print axioms polynomial_estimate
#print axioms polynomial_tendsto

end Graviterra.Shear
end
