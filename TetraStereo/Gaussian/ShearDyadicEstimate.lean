import TetraStereo.Gaussian.ShearDyadicLift
import TetraStereo.Gaussian.ShearLeading
import TetraStereo.Gaussian.ShearDecay

/-!
# Graviterra — finite estimates for nonzero dyadic integer polynomials

A leading coefficient visible at depth k costs at most k bits of kernel
per word at every subsequent depth. The rest of the bound depends only
on the degree. In particular all lower coefficients may vary with depth.
-/

noncomputable section
namespace Graviterra.Shear.DyadicLift
open Dyadic Polynomial Filter Topology

private lemma via_annihilator {V : Type} [AddCommGroup V] [IsAddCyclic V] [Finite V]
    {a b : ℕ} (hb : 0 < b) (h : ∀ x : V, a • x = 0 → b • x = 0) :
    null (a : AddMonoid.End V) ≤ b := by
  have hin : (a : AddMonoid.End V).ker ≤ (b : AddMonoid.End V).ker := fun x => h x
  exact (Nat.card_le_card_of_injective (Set.inclusion hin) (Set.inclusion_injective hin)).trans
    (cyclic_torsion (V := V) hb)

lemma residue_torsion {k : ℕ} {a : Int2} (h : ev k a ≠ 0) (N : ℕ) :
    null ((ev N a).val : AddMonoid.End (Res N)) ≤ 2^k := by
  obtain ⟨r,hr⟩ := cofactor h N
  apply via_annihilator (by positivity)
  intro x hx
  rw [nsmul_eq_mul,ZMod.natCast_zmod_val] at hx
  rw [nsmul_eq_mul, ← hr, mul_comm (ev N a), mul_assoc, hx, mul_zero]

lemma scalar_count {k : ℕ} {a : Int2} (h : ev k a ≠ 0) (N m : ℕ) :
    null (repr N a : AddMonoid.End (Stage N m)) ≤ (2^k)^(8^m) := by
  rw [repr, Int.cast_natCast]
  induction m with
  | zero =>
    rw [pow_zero, pow_one]
    exact residue_torsion h N
  | succ m ih =>
    change null ((ev N a).val : AddMonoid.End (Oct (Stage N m))) ≤ _
    rw [null_nsmul_oct, pow_succ 8 m, pow_mul]
    exact Nat.pow_le_pow_left ih 8

theorem count {k N : ℕ} {p : Int2[X]} (h : ev k p.leadingCoeff ≠ 0)
    (le : k ≤ N) (m : ℕ) :
    null (aeval (U N m) (truncate N p)) ≤
      (2^k)^(8^m) * null (U N m - 1)^p.natDegree := by
  refine (stage_leading _ _ _).trans ?_
  rw [leading h le, degree h le]
  exact (null_mul_le _ _).trans (Nat.mul_le_mul (scalar_count h _ _) (null_pow_le _ _))

theorem estimate {k N : ℕ} {p : Int2[X]} (h : ev k p.leadingCoeff ≠ 0)
    (le : k ≤ N) (m : ℕ) :
    defect (aeval (U N m) (truncate N p)) ≤
      Real.log (2^k) / (N * Real.log 2) + p.natDegree * defect (U N m - 1) := by
  have hpos := null_pos (U N m - 1)
  have e := Real.log_le_log (Nat.cast_pos.mpr (null_pos _))
    (Nat.cast_le.mpr (count h le m) : (_ : ℝ) ≤ _)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at e
  rw [Real.log_mul (by positivity) (by positivity)] at e
  simp only [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at e
  unfold defect
  apply (div_le_div_of_nonneg_right e (Real.log_natCast_nonneg _)).trans_eq
  rw [add_div, mul_div_assoc (p.natDegree : ℝ), log_card_stage,
    mul_div_mul_left _ _ (by positivity), Real.log_pow]
  rfl

/-- Uniformity in every coefficient except the depth witness for the leading
one. The polynomial and all its other coefficients may change at every step. -/
theorem decay {ι : Type*} {l : Filter ι} {N m : ι → ℕ} {d k : ℕ} {p : ι → Int2[X]}
    (hN : Tendsto N l atTop) (hm : Tendsto m l atTop)
    (hp : ∀ᶠ i in l, ev k (p i).leadingCoeff ≠ 0 ∧ (p i).natDegree ≤ d) :
    Tendsto (fun i => defect (aeval (U (N i) (m i)) (truncate (N i) (p i)))) l (𝓝 0) := by
  have h₁ : Tendsto (fun i => defect (U (N i) (m i) - 1)) l (𝓝 0) := by
    simpa only [Int.cast_one] using shift_tendsto hN hm (fun _ => 1)
  have hn : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have h₂ : Tendsto (fun i => Real.log (2^k) / (N i * Real.log 2)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hn.atTop_mul_const (Real.log_pos one_lt_two))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero, zero_add] using h₂.add (h₁.const_mul (d : ℝ)))
    (Eventually.of_forall fun _ => defect_nonneg _) ?_
  filter_upwards [hN.eventually (eventually_ge_atTop k),hp] with i le hi
  exact (estimate hi.1 le (m i)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.2) (defect_nonneg _)))

theorem tendsto {ι : Type*} {l : Filter ι} {N m : ι → ℕ}
    (hN : Tendsto N l atTop) (hm : Tendsto m l atTop) {p : Int2[X]} (hp : p ≠ 0) :
    Tendsto (fun i => defect (aeval (U (N i) (m i)) (truncate (N i) p))) l (𝓝 0) := by
  obtain ⟨k,hk⟩ := witness (leadingCoeff_ne_zero.mpr hp)
  exact decay (p := fun _ => p) hN hm (Eventually.of_forall fun _ => ⟨hk,le_rfl⟩)

#print axioms residue_torsion
#print axioms scalar_count
#print axioms count
#print axioms estimate
#print axioms decay
#print axioms tendsto

end Graviterra.Shear.DyadicLift
end
