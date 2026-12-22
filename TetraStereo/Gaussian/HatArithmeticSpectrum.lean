import TetraStereo.Gaussian.HatArithmeticValue

/-!
# Graviterra — all scalar values and divisibility up to a slow denominator

Integral powers with exponent floor(Nr) attain every r in the closed unit
interval. Even at equal limiting values, the excess exponent needed for a
finite divisibility comparison is negligible. This supplies an exact
divisibility test in the localized center.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter
open scoped Topology

variable {S : System} {N : ℕ → ℕ}

def interpolate (N : ℕ → ℕ) (r : ℝ) := digits fun i => ⌊(N i:ℝ)*r⌋₊

theorem all_values (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    value (scalarSeq S (interpolate N r)) = r := by
  apply tendsto_nhds_unique (scalar_value_limit d _)
  have h (i : ℕ) : truncated (N i) (interpolate N r i) =
      (⌊(N i:ℝ)*r⌋₊ : ℝ) / N i := by
    have hl : ⌊(N i:ℝ)*r⌋₊ ≤ N i := by
      apply (Nat.cast_le (α := ℝ)).mp
      exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hr)).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg _) hr')
    simp only [truncated,interpolate,digits,Nat.cast_pow,Nat.cast_ofNat,
      bits_power,min_eq_right hl]
  have ht : Tendsto (fun i => 1/(N i:ℝ)) (along S) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hm := (tendsto_const_nhds (x := r)).sub ht
  rw [sub_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hm tendsto_const_nhds ?_ ?_
  · intro i
    dsimp only
    rw [h,le_div_iff₀ (Nat.cast_pos.mpr (d.pos i)),sub_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (d.pos i).ne'),mul_comm]
    exact (sub_le_iff_le_add).mpr (Nat.lt_floor_add_one _).le
  intro i
  dsimp only
  rw [h,div_le_iff₀ (Nat.cast_pos.mpr (d.pos i)),mul_comm r]
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hr)

def correctionPower (N : ℕ → ℕ) (a b : ℕ → ℤ) (i : ℕ) :=
  bits (N i) (a i) - bits (N i) (b i)

lemma scaled_gap (n k l : ℕ) :
    max ((k:ℝ)/n - (l:ℝ)/n) 0 = ((k-l:ℕ):ℝ)/n := by
  rw [← sub_div]
  rcases le_total l k with h|h
  · rw [Nat.cast_sub h,max_eq_left]
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) (Nat.cast_nonneg _)
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,max_eq_right]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr h)) (Nat.cast_nonneg _)

theorem slow_gap (d : Dyadic S N) {a b : ℕ → ℤ}
    (h : value (scalarSeq S a) ≤ value (scalarSeq S b)) :
    Slow S N (correctionPower N a b) := by
  have ht := ((scalar_value_limit d a).sub (scalar_value_limit d b)).max
    (tendsto_const_nhds (x := (0:ℝ)))
  rw [max_eq_right (sub_nonpos.mpr h)] at ht
  exact ht.congr fun i => scaled_gap (N i) _ _

theorem compare_finite (m : ℕ) (a b : ℤ) :
    ∃ c e : ℤ, 2^(bits m a - bits m b) * b = a*c + 2^m*e := by
  have hd : (2:ℤ)^bits m a ∣ 2^(bits m a - bits m b) * b := by
    refine (pow_dvd_pow _ (show bits m a ≤ bits m a - bits m b + bits m b by omega)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ (bits_dvd _ _)
  obtain ⟨q,hq⟩ := hd
  obtain ⟨x,y,h⟩ := bits_bezout m a
  exact ⟨x*q,y*q,by rw [hq,h,add_mul,mul_assoc,mul_assoc]⟩

theorem compare_seq (d : Dyadic S N) {a b : ℕ → ℤ}
    (h : value (scalarSeq S a) ≤ value (scalarSeq S b)) :
    ∃ (j : ℕ → ℕ) (c : ℕ → ℤ), Slow S N j ∧
      scalarSeq S (digits j * b) = scalarSeq S (a * c) := by
  choose c e he using fun i => compare_finite (N i) (a i) (b i)
  refine ⟨correctionPower N a b,c,slow_gap d h,?_⟩
  change liftEnd S (fun i => (↑((digits (correctionPower N a b) * b) i) : AddMonoid.End (S.V i))) =
    liftEnd S (fun i => (↑((a * c) i) : AddMonoid.End (S.V i)))
  apply congrArg (liftEnd S)
  funext i
  apply AddMonoidHom.ext
  intro x
  change (digits (correctionPower N a b) i * b i) • x = (a i * c i) • x
  have hc : ((2:ℤ)^N i) • x = 0 := by
    have h0 := (d.free i).killed x
    rw [← natCast_zsmul x,Nat.cast_pow,Nat.cast_ofNat] at h0
    exact h0
  rw [digits,correctionPower,Nat.cast_pow,Nat.cast_ofNat,he,add_smul,mul_comm (2^N i:ℤ),
    mul_smul _ ((2:ℤ)^N i),hc,smul_zero,add_zero]

#print axioms all_values
#print axioms slow_gap
#print axioms compare_finite
#print axioms compare_seq

end Graviterra.Hat.Arithmetic
