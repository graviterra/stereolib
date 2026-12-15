import TetraStereo.Combinatorics.UniversalBinaryEvalCore

/-!
# A quadratic bit bound for every fixed polynomial test

Charge each leaf the largest of its three word lengths plus two, and
each operation one. The mass at an expression bounds its output width
plus one. The product of the two child masses therefore pays for each
arithmetic operation, while the square of their sum pays simultaneously
for that operation and both recursive calls. No bound on the number of
variables or the depth of the formula is assumed.
-/

namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime
variable {α : Type}

def mass (ρ : α → Fraction) : Expr α → ℕ
  | .var i => (ρ i).width + 2
  | .rat q => (Fraction.encode q).width + 2
  | .add a b | .sub a b | .mul a b => mass ρ a + mass ρ b + 1

def weight (ρ : α → Fraction) : Formula α → ℕ
  | .top | .bot => 1
  | .lt a b | .le a b | .eq a b => mass ρ a + mass ρ b + 1
  | .and f g | .or f g => weight ρ f + weight ρ g + 1
  | .not f => weight ρ f + 1

def exprLiterals : Expr α → ℕ
  | .var _ => 0
  | .rat q => (Fraction.encode q).width
  | .add a b | .sub a b | .mul a b => max (exprLiterals a) (exprLiterals b)

def literals : Formula α → ℕ
  | .top | .bot => 0
  | .lt a b | .le a b | .eq a b => max (exprLiterals a) (exprLiterals b)
  | .and f g | .or f g => max (literals f) (literals g)
  | .not f => literals f

private def Within (a : Meter Fraction) (m : ℕ) :=
  a.out.width + 1 ≤ m ∧ a.steps ≤ 2000*m^2

private theorem feed_steps {β : Type} {op : Fraction → Fraction → Meter β}
    {a b : Meter Fraction} {m n : ℕ} (ha : Within a m) (hb : Within b n)
    (c : ∀ x y, (op x y).steps ≤ 2000 * (x.width+1) * (y.width+1)) :
    (feed op a b).steps ≤ 2000*(m+n+1)^2 := by
  have t : (op a.out b.out).steps ≤ 2000*m*n :=
    (c _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha.1) hb.1)
  simp only [feed]
  linarith only [ha.2,hb.2,t,Nat.zero_le (m*n),Nat.zero_le m,Nat.zero_le n]

private theorem feed_within {op : Fraction → Fraction → Meter Fraction}
    {a b : Meter Fraction} {m n : ℕ} (ha : Within a m) (hb : Within b n)
    (w : ∀ x y, (op x y).out.width ≤ x.width+y.width+2)
    (c : ∀ x y, (op x y).steps ≤ 2000 * (x.width+1) * (y.width+1)) :
    Within (feed op a b) (m+n+1) := by
  refine ⟨?_,feed_steps ha hb c⟩
  simp only [feed]
  have x := ha.1
  have y := hb.1
  have z := w a.out b.out
  omega

private theorem eval_within (ρ : α → Fraction) (a : Expr α) :
    Within (eval ρ a) (mass ρ a) := by
  induction a with
  | var i | rat i => simp [Within,eval,mass]
  | add a b u v => exact feed_within u v Fraction.plus_width Fraction.plus_steps
  | sub a b u v => exact feed_within u v Fraction.minus_width Fraction.minus_steps
  | mul a b u v => exact feed_within u v Fraction.times_width Fraction.times_steps

theorem eval_width (ρ : α → Fraction) (a : Expr α) :
    (eval ρ a).out.width + 1 ≤ mass ρ a := (eval_within ρ a).1

theorem eval_steps (ρ : α → Fraction) (a : Expr α) :
    (eval ρ a).steps ≤ 2000 * (mass ρ a)^2 := (eval_within ρ a).2

/-- A separate budget per comparison retains additivity across independent tests. -/
def budget (ρ : α → Fraction) : Formula α → ℕ
  | .top | .bot => 0
  | .lt a b | .le a b | .eq a b => 2000 * (mass ρ a + mass ρ b + 1)^2
  | .and f g | .or f g => budget ρ f + budget ρ g + 1
  | .not f => budget ρ f + 1

theorem check_budget (ρ : α → Fraction) (f : Formula α) :
    (check ρ f).steps ≤ budget ρ f := by
  induction f with
  | top | bot => exact le_rfl
  | lt a b => exact feed_steps (eval_within ρ a) (eval_within ρ b) Fraction.lt_steps
  | le a b => exact feed_steps (eval_within ρ a) (eval_within ρ b) Fraction.le_steps
  | eq a b => exact feed_steps (eval_within ρ a) (eval_within ρ b) Fraction.eq_steps
  | and _ _ u v | or _ _ u v => exact Nat.add_le_add_right (Nat.add_le_add u v) 1
  | not _ u => exact Nat.add_le_add_right u 1

theorem budget_le (ρ : α → Fraction) (f : Formula α) : budget ρ f ≤ 2000 * (weight ρ f)^2 := by
  induction f with
  | top | bot => exact Nat.zero_le _
  | lt | le | eq => exact le_rfl
  | and f g u v | or f g u v =>
    simp only [budget,weight]
    linarith only [u,v,Nat.zero_le (weight ρ f * weight ρ g),Nat.zero_le (weight ρ f),
      Nat.zero_le (weight ρ g)]
  | not f u =>
    simp only [budget,weight]
    linarith only [u,Nat.zero_le (weight ρ f)]

theorem check_steps (ρ : α → Fraction) (f : Formula α) :
    (check ρ f).steps ≤ 2000 * (weight ρ f)^2 :=
  (check_budget ρ f).trans (budget_le ρ f)

theorem mass_bound (ρ : α → Fraction) (a : Expr α) (B : ℕ)
    (h : ∀ i, (ρ i).width ≤ B) (p : exprLiterals a ≤ B) :
    mass ρ a ≤ (B+2)*Work.exprNodes a := by
  induction a with
  | var i => simpa only [mass,Work.exprNodes,mul_one] using Nat.add_le_add_right (h i) 2
  | rat q => simpa only [mass,Work.exprNodes,mul_one,exprLiterals] using Nat.add_le_add_right p 2
  | add a b u v | sub a b u v | mul a b u v =>
    simp only [exprLiterals,max_le_iff] at p
    simp only [mass,Work.exprNodes,Nat.mul_add,Nat.mul_one]
    have x := u p.1
    have y := v p.2
    omega

theorem weight_bound (ρ : α → Fraction) (f : Formula α) (B : ℕ)
    (h : ∀ i, (ρ i).width ≤ B) (p : literals f ≤ B) :
    weight ρ f ≤ (B+2)*Work.formulaNodes f := by
  induction f with
  | top | bot => simp only [weight,Work.formulaNodes,Nat.mul_one]; omega
  | lt a b | le a b | eq a b =>
    simp only [literals,max_le_iff] at p
    simp only [weight,Work.formulaNodes,Nat.mul_add,Nat.mul_one]
    have x := mass_bound ρ a B h p.1
    have y := mass_bound ρ b B h p.2
    omega
  | and f g u v | or f g u v =>
    simp only [literals,max_le_iff] at p
    simp only [weight,Work.formulaNodes,Nat.mul_add,Nat.mul_one]
    have x := u p.1
    have y := v p.2
    omega
  | not f u =>
    have x := u p
    simp only [weight,Work.formulaNodes,Nat.mul_add,Nat.mul_one]
    omega

theorem weight_le (ρ : α → Fraction) (f : Formula α) (B : ℕ) (h : ∀ i, (ρ i).width ≤ B) :
    weight ρ f ≤ (max B (literals f)+2)*Work.formulaNodes f :=
  weight_bound ρ f _ (fun i => (h i).trans (le_max_left _ _)) (le_max_right _ _)

assert_kernel_only eval_width
assert_kernel_only eval_steps
assert_kernel_only check_budget
assert_kernel_only budget_le
assert_kernel_only check_steps
assert_kernel_only mass_bound
assert_kernel_only weight_bound
assert_kernel_only weight_le

end TetraStereo.Combinatorics.Universal.Binary
