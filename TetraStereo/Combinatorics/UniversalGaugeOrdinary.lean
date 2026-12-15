import TetraStereo.Combinatorics.UniversalGaugeTripodColor

/-!
# Uniform separation for ordinary lengths across two layers

Take the axial spacing parameter K = 2. If center indices across the
layers differ by between 0.9L and 1.1L and L ≥ 1, every squared reading
with coefficient in [0,8] has square root between 12L and 16L.
Factoring a difference of squares gives a tolerance band that works
simultaneously for every such pair, independent of its exact spacing.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod

variable {L i j : ℕ} {ρ a b ε : ℝ}

theorem ordinary_roots (size : 1 ≤ L) (scale : ρ ∈ Set.Ioc (0:ℝ) 1)
    (lo : (9/10:ℝ)*L ≤ |(i:ℝ)-j|) (hi : |(i:ℝ)-j| ≤ (11/10:ℝ)*L)
    (ha : a ∈ Set.Icc (0:ℝ) 8) :
    12*(L:ℝ) ≤ Real.sqrt (base 2 i j + a*ρ^2) ∧
      Real.sqrt (base 2 i j + a*ρ^2) ≤ 16*(L:ℝ) := by
  have one : (1:ℝ) ≤ L := by exact_mod_cast size
  have scaled : a*ρ^2 ≤ 8 := by
    have small := (sq_le_sq₀ scale.1.le zero_le_one).mpr scale.2
    exact (mul_le_mul_of_nonneg_left small ha.1).trans (by simpa using ha.2)
  have ls := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr lo
  have us := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hi
  rw [sq_abs] at ls us
  have ax : base 2 i j = 192*((i:ℝ)-j)^2 := by norm_num [base]; ring
  rw [ax]
  have nn : 0 ≤ a*ρ^2 := mul_nonneg ha.1 (sq_nonneg _)
  have good : 0 ≤ 192*((i:ℝ)-j)^2+a*ρ^2 := by positivity
  rw [← sq_le_sq₀ (by positivity : 0 ≤ 12*(L:ℝ)) (Real.sqrt_nonneg _),
    ← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ 16*(L:ℝ)),Real.sq_sqrt good]
  constructor
  · linarith only [ls,nn,sq_nonneg (L:ℝ)]
  linarith only [us,scaled,(sq_le_sq₀ zero_le_one (Nat.cast_nonneg _)).mpr one]

theorem ordinary_bounds (size : 1 ≤ L) (scale : ρ ∈ Set.Ioc (0:ℝ) 1)
    (lo : (9/10:ℝ)*L ≤ |(i:ℝ)-j|) (hi : |(i:ℝ)-j| ≤ (11/10:ℝ)*L)
    (ha : a ∈ Set.Icc (0:ℝ) 8) (hb : b ∈ Set.Icc (0:ℝ) 8) :
    let gap := |Real.sqrt (base 2 i j + a*ρ^2) - Real.sqrt (base 2 i j + b*ρ^2)|
    gap * (24*L) ≤ |a-b| * ρ^2 ∧ |a-b| * ρ^2 ≤ gap * (32*L) := by
  let x := Real.sqrt (base 2 i j + a*ρ^2)
  let y := Real.sqrt (base 2 i j + b*ρ^2)
  have hx : 12*(L:ℝ) ≤ x ∧ x ≤ 16*(L:ℝ) := ordinary_roots size scale lo hi ha
  have hy : 12*(L:ℝ) ≤ y ∧ y ≤ 16*(L:ℝ) := ordinary_roots size scale lo hi hb
  have sq (c : ℝ) (hc : 0 ≤ c) :
      Real.sqrt (base 2 i j + c*ρ^2)^2 = base 2 i j + c*ρ^2 :=
    Real.sq_sqrt (by unfold base; positivity)
  have eq : |x-y| * (x+y) = |a-b| * ρ^2 := by
    have pos : 0 ≤ x+y := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← abs_of_nonneg pos,← abs_mul,mul_comm (x-y),← sq_sub_sq]
    unfold x y
    rw [sq a ha.1,sq b hb.1,add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ρ)]
  change |x-y| * (24*L) ≤ _ ∧ _ ≤ |x-y| * (32*L)
  rw [← eq]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hx.1,hy.1]) (abs_nonneg _),
    mul_le_mul_of_nonneg_left (by linarith only [hx.2,hy.2]) (abs_nonneg _)⟩

theorem ordinary_close_band (size : 1 ≤ L) (scale : ρ ∈ Set.Ioc (0:ℝ) 1)
    (lo : (9/10:ℝ)*L ≤ |(i:ℝ)-j|) (hi : |(i:ℝ)-j| ≤ (11/10:ℝ)*L)
    (ha : a ∈ Set.Icc (0:ℝ) 8) (hb : b ∈ Set.Icc (0:ℝ) 8) (small : |a-b| ≤ 8/3) :
    |Real.sqrt (base 2 i j + a*ρ^2) - Real.sqrt (base 2 i j + b*ρ^2)| ≤ ρ^2/(9*L) := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 9*L)]
  linarith only [(ordinary_bounds size scale lo hi ha hb).1,
    mul_le_mul_of_nonneg_right small (sq_nonneg ρ)]

theorem ordinary_far_band (size : 1 ≤ L) (scale : ρ ∈ Set.Ioc (0:ℝ) 1)
    (lo : (9/10:ℝ)*L ≤ |(i:ℝ)-j|) (hi : |(i:ℝ)-j| ≤ (11/10:ℝ)*L)
    (ha : a ∈ Set.Icc (0:ℝ) 8) (hb : b ∈ Set.Icc (0:ℝ) 8) (large : 16/3 ≤ |a-b|) :
    ρ^2/(6*L) ≤ |Real.sqrt (base 2 i j + a*ρ^2) - Real.sqrt (base 2 i j + b*ρ^2)| := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 6*L)]
  linarith only [(ordinary_bounds size scale lo hi ha hb).2,
    mul_le_mul_of_nonneg_right large (sq_nonneg ρ)]

theorem ordinary_band_iff (size : 1 ≤ L) (scale : ρ ∈ Set.Ioc (0:ℝ) 1)
    (lo : (9/10:ℝ)*L ≤ |(i:ℝ)-j|) (hi : |(i:ℝ)-j| ≤ (11/10:ℝ)*L)
    (ha : a ∈ Set.Icc (0:ℝ) 8) (hb : b ∈ Set.Icc (0:ℝ) 8)
    (promise : |a-b| ≤ 8/3 ∨ 16/3 ≤ |a-b|) (low : ρ^2/(9*L) ≤ ε) (high : ε < ρ^2/(6*L)) :
    |Real.sqrt (base 2 i j + a*ρ^2) - Real.sqrt (base 2 i j + b*ρ^2)| ≤ ε ↔ |a-b| ≤ 8/3 := by
  refine ⟨fun h => ?_,fun small => (ordinary_close_band size scale lo hi ha hb small).trans low⟩
  exact promise.resolve_right fun large =>
    high.not_ge ((ordinary_far_band size scale lo hi ha hb large).trans h)

theorem ordinary_threshold (size : 1 ≤ L) (scale : ρ ∈ Set.Ioc (0:ℝ) 1) :
    ρ^2/(9*L) ≤ ρ^2/(7*L) ∧ ρ^2/(7*L) < ρ^2/(6*L) := by
  have pos : (0:ℝ) < L := by exact_mod_cast (show 0 < L from size)
  exact ⟨(div_lt_div_of_pos_left (sq_pos_of_pos scale.1) (by positivity) (by linarith)).le,
    div_lt_div_of_pos_left (sq_pos_of_pos scale.1) (by positivity) (by linarith)⟩

theorem ordinary_close (size : 1 ≤ L) (scale : ρ ∈ Set.Ioc (0:ℝ) 1)
    (lo : (9/10:ℝ)*L ≤ |(i:ℝ)-j|) (hi : |(i:ℝ)-j| ≤ (11/10:ℝ)*L)
    (ha : a ∈ Set.Icc (0:ℝ) 8) (hb : b ∈ Set.Icc (0:ℝ) 8) (small : |a-b| ≤ 8/3) :
    |Real.sqrt (base 2 i j + a*ρ^2) - Real.sqrt (base 2 i j + b*ρ^2)| ≤ ρ^2/(7*L) :=
  (ordinary_close_band size scale lo hi ha hb small).trans (ordinary_threshold size scale).1

theorem ordinary_far (size : 1 ≤ L) (scale : ρ ∈ Set.Ioc (0:ℝ) 1)
    (lo : (9/10:ℝ)*L ≤ |(i:ℝ)-j|) (hi : |(i:ℝ)-j| ≤ (11/10:ℝ)*L)
    (ha : a ∈ Set.Icc (0:ℝ) 8) (hb : b ∈ Set.Icc (0:ℝ) 8) (large : 16/3 ≤ |a-b|) :
    ρ^2/(7*L) < |Real.sqrt (base 2 i j + a*ρ^2) - Real.sqrt (base 2 i j + b*ρ^2)| :=
  (ordinary_threshold size scale).2.trans_le (ordinary_far_band size scale lo hi ha hb large)

theorem ordinary_iff (size : 1 ≤ L) (scale : ρ ∈ Set.Ioc (0:ℝ) 1)
    (lo : (9/10:ℝ)*L ≤ |(i:ℝ)-j|) (hi : |(i:ℝ)-j| ≤ (11/10:ℝ)*L)
    (ha : a ∈ Set.Icc (0:ℝ) 8) (hb : b ∈ Set.Icc (0:ℝ) 8)
    (promise : |a-b| ≤ 8/3 ∨ 16/3 ≤ |a-b|) :
    |Real.sqrt (base 2 i j + a*ρ^2) - Real.sqrt (base 2 i j + b*ρ^2)| ≤ ρ^2/(7*L) ↔
      |a-b| ≤ 8/3 :=
  ordinary_band_iff size scale lo hi ha hb promise
    (ordinary_threshold size scale).1 (ordinary_threshold size scale).2

assert_kernel_only ordinary_roots
assert_kernel_only ordinary_bounds
assert_kernel_only ordinary_close_band
assert_kernel_only ordinary_far_band
assert_kernel_only ordinary_band_iff
assert_kernel_only ordinary_threshold
assert_kernel_only ordinary_close
assert_kernel_only ordinary_far
assert_kernel_only ordinary_iff
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
