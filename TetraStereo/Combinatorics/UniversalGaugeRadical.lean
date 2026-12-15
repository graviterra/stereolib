import TetraStereo.Combinatorics.UniversalGaugeBottleneck

/-!
# Exact comparison of ordinary and squared length discrepancies

A length discrepancy is represented by the two squared distances.
Comparing its square against another reduces to testing
`t + √q ≤ √p`. Move the term `t` to the side where its contribution
is nonnegative before squaring. The residual after that first
squaring has a separate sign test. Only the final comparison involves
fourth-degree rational expressions. The two metrics use different
orders, so each can run its own bottleneck optimization.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge

def ratOps : Ops ℚ := ⟨0,fun a b => decide (a ≤ b)⟩

theorem rat_interprets : Interprets ratOps (fun q : ℚ => (q : ℝ)) where
  zero := Rat.cast_zero
  le a b := by simp [ratOps]

def squaredGap (a b : ℚ) := |a-b|

theorem squaredGap_cast (a b : ℚ) : (squaredGap a b : ℝ) = |(a : ℝ)-b| := by
  rw [squaredGap,Rat.cast_abs,Rat.cast_sub]

/-- Rational test for t + √q ≤ √p when p and q are nonnegative. -/
def radicalLe (t p q : ℚ) : Bool :=
  if 0 ≤ t then
    let z := p - q - t^2
    decide (0 ≤ z) && decide (4*t^2*q ≤ z^2)
  else
    let z := q - p - t^2
    decide (z ≤ 0) || decide (z^2 ≤ 4*t^2*p)

private theorem residual_right {a b : ℝ} (ha : 0 ≤ a) :
    a ≤ b ↔ 0 ≤ b ∧ a^2 ≤ b^2 :=
  ⟨fun le => ⟨ha.trans le,(sq_le_sq₀ ha (ha.trans le)).mpr le⟩,
    fun ⟨hb,le⟩ => (sq_le_sq₀ ha hb).mp le⟩

private theorem residual_left {a b : ℝ} (hb : 0 ≤ b) :
    a ≤ b ↔ a ≤ 0 ∨ a^2 ≤ b^2 := by
  by_cases ha : a ≤ 0
  · exact iff_of_true (ha.trans hb) (.inl ha)
  rw [or_iff_right ha,sq_le_sq₀ (le_of_not_ge ha) hb]

private theorem positive_case {t p q : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    t + Real.sqrt q ≤ Real.sqrt p ↔
      0 ≤ p-q-t^2 ∧ 4*t^2*q ≤ (p-q-t^2)^2 := by
  have first : t + Real.sqrt q ≤ Real.sqrt p ↔ 2*t*Real.sqrt q ≤ p-q-t^2 := by
    rw [← sq_le_sq₀ (add_nonneg ht (Real.sqrt_nonneg q)) (Real.sqrt_nonneg p),
      Real.sq_sqrt hp,add_sq,Real.sq_sqrt hq]
    constructor <;> intro h <;> linarith
  rw [first,residual_right (by positivity : 0 ≤ 2*t*Real.sqrt q),
    mul_pow,Real.sq_sqrt hq,mul_pow]
  norm_num

private theorem negative_case {t p q : ℝ} (ht : t < 0) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    t + Real.sqrt q ≤ Real.sqrt p ↔
      q-p-t^2 ≤ 0 ∨ (q-p-t^2)^2 ≤ 4*t^2*p := by
  have nt := neg_nonneg.mpr ht.le
  have first : t + Real.sqrt q ≤ Real.sqrt p ↔ q-p-t^2 ≤ 2*(-t)*Real.sqrt p := by
    rw [show t + Real.sqrt q ≤ Real.sqrt p ↔ Real.sqrt q ≤ -t + Real.sqrt p by
      constructor <;> intro h <;> linarith]
    rw [← sq_le_sq₀ (Real.sqrt_nonneg q) (add_nonneg nt (Real.sqrt_nonneg p)),
      Real.sq_sqrt hq,add_sq,Real.sq_sqrt hp]
    constructor <;> intro h <;> linarith
  rw [first,residual_left (by positivity : 0 ≤ 2*(-t)*Real.sqrt p),
    mul_pow,Real.sq_sqrt hp,mul_pow,neg_sq]
  norm_num

theorem radicalLe_iff (t p q : ℚ) (hp : 0 ≤ (p : ℝ)) (hq : 0 ≤ (q : ℝ)) :
    radicalLe t p q = true ↔ (t : ℝ) + Real.sqrt q ≤ Real.sqrt p := by
  unfold radicalLe
  split
  next h =>
    rw [positive_case (by exact_mod_cast h : 0 ≤ (t : ℝ)) hp hq]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    norm_cast
  next h =>
    rw [negative_case (by exact_mod_cast lt_of_not_ge h : (t : ℝ) < 0) hp hq]
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    norm_cast

private def total (x : ℚ × ℚ) : ℚ := max x.1 0 + max x.2 0

private def product (x : ℚ × ℚ) : ℚ := 4 * max x.1 0 * max x.2 0

def lengthOps : Ops (ℚ × ℚ) :=
  ⟨(0,0),fun x y => radicalLe (total x - total y) (product x) (product y)⟩

noncomputable def lengthVal (x : ℚ × ℚ) : ℝ :=
  |Real.sqrt (x.1 : ℝ) - Real.sqrt (x.2 : ℝ)|

private theorem product_nonneg (x : ℚ × ℚ) : 0 ≤ (product x : ℝ) := by
  unfold product
  positivity

private theorem expand_gap (x : ℚ × ℚ) :
    lengthVal x ^ 2 = (total x : ℝ) - Real.sqrt (product x) := by
  have clip (a : ℚ) : ((max a 0 : ℚ) : ℝ) = Real.sqrt (a : ℝ) ^ 2 := by
    rw [Rat.cast_max,Rat.cast_zero,Real.sq_sqrt']
  have sq : (product x : ℝ) = (2*Real.sqrt x.1*Real.sqrt x.2)^2 := by
    simp only [product,Rat.cast_mul,clip]
    norm_num
    ring
  rw [lengthVal,sq_abs,sq,Real.sqrt_sq (by positivity),total,Rat.cast_add,clip,clip]
  ring

theorem length_interprets : Interprets lengthOps lengthVal where
  zero := by simp [lengthOps,lengthVal]
  le x y := by
    change radicalLe _ _ _ = true ↔ _
    rw [radicalLe_iff _ _ _ (product_nonneg x) (product_nonneg y),
      ← sq_le_sq₀ (show 0 ≤ lengthVal x from abs_nonneg _)
        (show 0 ≤ lengthVal y from abs_nonneg _),expand_gap,expand_gap,Rat.cast_sub]
    constructor <;> intro h <;> linarith

/-- A common positive coordinate scale divides ordinary length errors once. -/
theorem length_scaled (a b s : ℚ) (pos : 0 < s) :
    lengthVal (a/s^2,b/s^2) = lengthVal (a,b)/(s : ℝ) := by
  have hs : 0 ≤ (s : ℝ) := by exact_mod_cast pos.le
  simp only [lengthVal,Rat.cast_div,Rat.cast_pow,Real.sqrt_div' _ (sq_nonneg (s : ℝ)),
    Real.sqrt_sq hs,← sub_div,abs_div,abs_of_nonneg hs]

theorem squaredGap_scaled (a b s : ℚ) :
    squaredGap (a/s^2) (b/s^2) = squaredGap a b/s^2 := by
  rw [squaredGap,squaredGap,← sub_div,abs_div,abs_of_nonneg (sq_nonneg s)]

assert_kernel_only rat_interprets
assert_kernel_only squaredGap_cast
assert_kernel_only radicalLe_iff
assert_kernel_only length_interprets
assert_kernel_only length_scaled
assert_kernel_only squaredGap_scaled
end TetraStereo.Combinatorics.UniversalStereo.Gauge
