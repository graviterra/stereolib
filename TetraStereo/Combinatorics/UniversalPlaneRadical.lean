import TetraStereo.Combinatorics.UniversalSyntax

/-!
# Exact arithmetic for sums and products of rational square roots

The executable data contain only rational numbers and pairs. Real
evaluation need not be injective. In particular the same root can be
adjoined twice, or its value may already lie in the smaller system.
Positivity is decided by comparing squares only after checking signs.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane

structure Ops (A : Type) where
  rat : ℚ → A
  add : A → A → A
  sub : A → A → A
  mul : A → A → A
  pos : A → Bool

variable {A : Type}

structure Sound (o : Ops A) (v : A → ℝ) : Prop where
  rat : ∀ q : ℚ, v (o.rat q) = (q : ℝ)
  add : ∀ x y, v (o.add x y) = v x + v y
  sub : ∀ x y, v (o.sub x y) = v x - v y
  mul : ∀ x y, v (o.mul x y) = v x * v y
  pos : ∀ x, o.pos x = true ↔ 0 < v x

def base : Ops ℚ where
  rat := id
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  pos x := decide (0 < x)

theorem base_sound : Sound base (fun x => (x : ℝ)) := by
  constructor <;> intros <;> simp [base]

noncomputable def extVal (v : A → ℝ) (q : ℚ) (x : A × A) : ℝ :=
  v x.1 + v x.2 * Real.sqrt q

/-- The multiplier of the two radical coefficients is the square
of the real square root, including when the input is nonpositive. -/
def extend (o : Ops A) (q : ℚ) : Ops (A × A) where
  rat r := (o.rat r, o.rat 0)
  add x y := (o.add x.1 y.1, o.add x.2 y.2)
  sub x y := (o.sub x.1 y.1, o.sub x.2 y.2)
  mul x y :=
    (o.add (o.mul x.1 y.1) (o.mul (o.mul x.2 y.2) (o.rat (max q 0))),
     o.add (o.mul x.1 y.2) (o.mul x.2 y.1))
  pos x :=
    if o.pos x.2 then
      o.pos x.1 || o.pos (o.sub (o.mul (o.mul x.2 x.2) (o.rat (max q 0))) (o.mul x.1 x.1))
    else
      o.pos x.1 && o.pos (o.sub (o.mul x.1 x.1) (o.mul (o.mul x.2 x.2) (o.rat (max q 0))))

private theorem add_pos_right_nonneg (a z : ℝ) (hz : 0 ≤ z) :
    (0 < a ∨ a ^ 2 < z ^ 2) ↔ 0 < a + z := by
  by_cases ha : 0 < a
  · exact iff_of_true (.inl ha) (add_pos_of_pos_of_nonneg ha hz)
  rw [or_iff_right ha, ← neg_sq a, sq_lt_sq₀ (neg_nonneg.mpr (le_of_not_gt ha)) hz]
  constructor <;> intro h <;> linarith

private theorem add_pos_right_nonpos (a z : ℝ) (hz : z ≤ 0) :
    (0 < a ∧ z ^ 2 < a ^ 2) ↔ 0 < a + z := by
  by_cases ha : 0 < a
  · rw [and_iff_right ha, ← neg_sq z, sq_lt_sq₀ (neg_nonneg.mpr hz) ha.le]
    constructor <;> intro h <;> linarith
  exact iff_of_false (fun h => ha h.1) (not_lt.mpr (add_nonpos (le_of_not_gt ha) hz))

theorem extend_sound {o : Ops A} {v : A → ℝ} (h : Sound o v) (q : ℚ) :
    Sound (extend o q) (extVal v q) := by
  have sqr : ((max q 0 : ℚ) : ℝ) = Real.sqrt (q : ℝ) ^ 2 := by
    rw [Rat.cast_max, Rat.cast_zero, Real.sq_sqrt']
  constructor
  · intro r
    simp [extVal, extend, h.rat]
  · intro x y
    simp only [extVal, extend, h.add]
    ring
  · intro x y
    simp only [extVal, extend, h.sub]
    ring
  · intro x y
    simp only [extVal, extend, h.add, h.mul, h.rat, sqr]
    ring
  · intro x
    have zz : v x.2 * v x.2 * Real.sqrt (q : ℝ) ^ 2 = (v x.2 * Real.sqrt q) ^ 2 := by ring
    by_cases hb : 0 < v x.2
    · simp only [extVal, extend, h.pos, hb, if_true, Bool.or_eq_true, h.sub, h.mul, h.rat,
        sqr, sub_pos, zz, ← sq (v x.1)]
      exact add_pos_right_nonneg _ _ (mul_nonneg hb.le (Real.sqrt_nonneg _))
    · simp only [extVal, extend, h.pos, hb, if_false, Bool.and_eq_true, h.sub, h.mul, h.rat,
        sqr, sub_pos, zz, ← sq (v x.1)]
      exact add_pos_right_nonpos _ _ (mul_nonpos_of_nonpos_of_nonneg
        (le_of_not_gt hb) (Real.sqrt_nonneg _))

assert_kernel_only base_sound
assert_kernel_only extend_sound

end TetraStereo.Combinatorics.UniversalStereo.Plane
