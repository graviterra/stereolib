import TetraStereo.Combinatorics.UniversalCarbonArithmetic

/-!
# Rational distance and angle intervals

Each endpoint may be absent, open or closed. The increasing function
x ↦ x·|x| removes square roots without discarding a sign. Its use for
both distance and cosine comparisons also handles negative cutoffs
and intervals straddling zero.
-/

namespace TetraStereo.Combinatorics.UniversalStereo

open HexagonStrip Universal UniversalCarbon
open scoped InnerProductSpace

structure Band where
  lower : Option ℚ := none
  upper : Option ℚ := none
  openLeft : Bool := false
  openRight : Bool := false
  deriving Repr, DecidableEq

namespace Band

def exactly (q : ℚ) : Band := { lower := some q, upper := some q }
def closed (a b : ℚ) : Band := { lower := some a, upper := some b }
def above (q : ℚ) : Band := { lower := some q, openLeft := true }

def contains (b : Band) (x : ℝ) : Prop :=
  (match b.lower with
  | none => True
  | some q => if b.openLeft then (q:ℝ) < x else (q:ℝ) ≤ x) ∧
  (match b.upper with
  | none => True
  | some q => if b.openRight then x < (q:ℝ) else x ≤ (q:ℝ))

@[simp] theorem exactly_iff (q : ℚ) (x : ℝ) : (exactly q).contains x ↔ x = q := by
  simp [contains,exactly,← le_antisymm_iff,eq_comm]

@[simp] theorem above_iff (q : ℚ) (x : ℝ) : (above q).contains x ↔ q < x := by
  simp [contains,above]

def signed (b : Band) : Band := { b with
  lower := b.lower.map fun q => q * |q|
  upper := b.upper.map fun q => q * |q| }

theorem strict_signed : StrictMono (fun x : ℝ => x * |x|) := by
  intro x y h
  change x * |x| < y * |y|
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans h.le)]
    exact mul_self_lt_mul_self hx h
  rcases le_total y 0 with hy|hy
  · rw [abs_of_nonpos hx,abs_of_nonpos hy]
    have hs := mul_self_lt_mul_self (neg_nonneg.mpr hy) (neg_lt_neg h)
    nlinarith
  rw [abs_of_nonpos hx,abs_of_nonneg hy]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne)]

theorem signed_iff (b : Band) (x : ℝ) :
    b.signed.contains (x * |x|) ↔ b.contains x := by
  have lt (a c : ℝ) : a * |a| < c * |c| ↔ a < c := strict_signed.lt_iff_lt
  have le (a c : ℝ) : a * |a| ≤ c * |c| ↔ a ≤ c := strict_signed.le_iff_le
  obtain ⟨l,u,b₁,b₂⟩ := b
  cases l <;> cases u <;> simp [signed,contains,lt,le]

def test {α : Type} (b : Band) (n d : Expr α) : Formula α :=
  .and (match b.lower with
  | none => .top
  | some q => if b.openLeft then .lt (.rat q * d) n else .le (.rat q * d) n)
  (match b.upper with
  | none => .top
  | some q => if b.openRight then .lt n (.rat q * d) else .le n (.rat q * d))

theorem test_iff {α : Type} (b : Band) (ρ : α → ℝ) (n d : Expr α)
    (hd : 0 < d.eval ρ) : (b.test n d).Holds ρ ↔ b.contains (n.eval ρ / d.eval ρ) := by
  obtain ⟨l,u,b₁,b₂⟩ := b
  cases l <;> cases u <;> cases b₁ <;> cases b₂ <;>
    simp [test,contains,lt_div_iff₀ hd,le_div_iff₀ hd,div_lt_iff₀ hd,div_le_iff₀ hd]

end Band

variable {α : Type}

def distanceTest (b : Band) (u : Vec α) : Formula α := b.signed.test (sqExpr u) 1

theorem distanceTest_iff (b : Band) (ρ : α → ℝ) (u : Vec α) :
    (distanceTest b u).Holds ρ ↔ b.contains ‖Vec.realize ρ u‖ := by
  rw [distanceTest,Band.test_iff _ _ _ _ (by simp),← Band.signed_iff b]
  simp [sq]

def dotTest (b : Band) (u v : Vec α) : Formula α := b.test (innerExpr u v) 1

theorem dotTest_iff (b : Band) (ρ : α → ℝ) (u v : Vec α) :
    (dotTest b u v).Holds ρ ↔ b.contains ⟪Vec.realize ρ u,Vec.realize ρ v⟫_ℝ := by
  rw [dotTest,Band.test_iff _ _ _ _ (by simp)]
  simp

def Bend (b : Band) (u v : V) : Prop :=
  0 < ‖u‖ * ‖v‖ ∧ b.contains (⟪u,v⟫_ℝ / (‖u‖ * ‖v‖))

def bendTest (b : Band) (u v : Vec α) : Formula α :=
  let d := sqExpr u * sqExpr v
  let t := innerExpr u v
  .and (.lt 0 d) (.or
    (.and (.le 0 t) (b.signed.test (t*t) d))
    (.and (.lt t 0) (b.signed.test (-(t*t)) d)))

theorem bendTest_iff (b : Band) (ρ : α → ℝ) (u v : Vec α) :
    (bendTest b u v).Holds ρ ↔ Bend b (Vec.realize ρ u) (Vec.realize ρ v) := by
  let d := sqExpr u * sqExpr v
  let m := ‖Vec.realize ρ u‖ * ‖Vec.realize ρ v‖
  have hd : d.eval ρ = m^2 := by simp [d,m,mul_pow]
  have hm : 0 ≤ m := by unfold m; positivity
  have hp : 0 < d.eval ρ ↔ 0 < m := by
    rw [hd]
    exact ⟨fun hh => lt_of_le_of_ne hm (by intro he; rw [← he] at hh; norm_num at hh),
      sq_pos_of_pos⟩
  simp only [bendTest,Formula.Holds,Expr.eval_ofNat,Nat.cast_zero,Bend]
  rw [hp]
  apply and_congr_right
  intro h
  have hd' := hp.mpr h
  rw [Band.test_iff _ _ _ _ hd',Band.test_iff _ _ _ _ hd',
    ← Band.signed_iff b,abs_div,abs_of_pos h,div_mul_div_comm]
  rw [Expr.eval_neg,Expr.eval_mul,eval_innerExpr,hd,pow_two]
  rcases lt_or_ge ⟪Vec.realize ρ u,Vec.realize ρ v⟫_ℝ 0 with hh|hh
  · simp [m,abs_of_neg hh,hh,not_le.mpr hh]
  · simp [m,abs_of_nonneg hh,hh,not_lt.mpr hh]

assert_kernel_only Band.signed_iff
assert_kernel_only Band.test_iff
assert_kernel_only distanceTest_iff
assert_kernel_only dotTest_iff
assert_kernel_only bendTest_iff

end TetraStereo.Combinatorics.UniversalStereo
