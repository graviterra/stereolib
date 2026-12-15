import TetraStereo.Combinatorics.UniversalQuantified

/-!
# Partial algebraic potentials

The input polynomials have rational coefficients. The extra operations are
strict. Both operands of a binary operation must be defined, even when
multiplied by zero, and a zeroth power still requires a defined base.
A real square root needs a nonnegative radicand and returns the nonnegative
root. Division requires a nonzero denominator of either sign.

The total function val supplies a candidate value for formal reasoning.
Only Value, which includes every domain guard, is the physical scalar
relation.
-/
namespace TetraStereo.Combinatorics.Universal

namespace Potential
inductive Binary where
  | add | sub | mul | div
  deriving Repr, DecidableEq

inductive Unary where
  | sqrt | pow (n : ℕ)
  deriving Repr, DecidableEq
end Potential

inductive Potential (α : Type) where
  | poly (e : Expr α)
  | bin (op : Potential.Binary) (a b : Potential α)
  | unary (op : Potential.Unary) (a : Potential α)
  deriving Repr, DecidableEq

namespace Potential
variable {α : Type}

def rat (q : ℚ) : Potential α := .poly (.rat q)
def add := @Potential.bin α .add
def sub := @Potential.bin α .sub
def mul := @Potential.bin α .mul
def div := @Potential.bin α .div
def sqrt := @Potential.unary α .sqrt
def pow (a : Potential α) (n : ℕ) := unary (.pow n) a

instance : Add (Potential α) := ⟨add⟩
instance : Sub (Potential α) := ⟨sub⟩
instance : Mul (Potential α) := ⟨mul⟩
instance : Div (Potential α) := ⟨div⟩
instance : Pow (Potential α) ℕ := ⟨pow⟩
instance : OfNat (Potential α) n := ⟨rat n⟩
instance : Neg (Potential α) := ⟨fun a => 0 - a⟩

noncomputable def Binary.apply (op : Binary) (x y : ℝ) : ℝ :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y

def Binary.guard (op : Binary) (y : ℝ) : Prop :=
  match op with
  | .div => y ≠ 0
  | _ => True

noncomputable def Unary.apply (op : Unary) (x : ℝ) : ℝ :=
  match op with
  | .sqrt => Real.sqrt x
  | .pow n => x^n

def Unary.guard (op : Unary) (x : ℝ) : Prop :=
  match op with
  | .sqrt => 0 ≤ x
  | .pow _ => True

noncomputable def val : Potential α → (α → ℝ) → ℝ
  | .poly e, ρ => e.eval ρ
  | .bin op a b, ρ => op.apply (a.val ρ) (b.val ρ)
  | .unary op a, ρ => op.apply (a.val ρ)

def Defined : Potential α → (α → ℝ) → Prop
  | .poly _, _ => True
  | .bin op a b, ρ => a.Defined ρ ∧ b.Defined ρ ∧ op.guard (b.val ρ)
  | .unary op a, ρ => a.Defined ρ ∧ op.guard (a.val ρ)

def Value (p : Potential α) (ρ : α → ℝ) (x : ℝ) : Prop := p.Defined ρ ∧ p.val ρ = x

theorem Value.unique {p : Potential α} {ρ : α → ℝ} {x y : ℝ}
    (h : p.Value ρ x) (k : p.Value ρ y) : x = y := h.2.symm.trans k.2

theorem value_poly (e : Expr α) (ρ : α → ℝ) (z : ℝ) :
    (poly e).Value ρ z ↔ e.eval ρ = z := by simp [Value,val,Defined]

theorem value_bin (op : Binary) (a b : Potential α) (ρ : α → ℝ) (z : ℝ) :
    (bin op a b).Value ρ z ↔
      ∃ x y, a.Value ρ x ∧ b.Value ρ y ∧ op.guard y ∧ op.apply x y = z := by
  constructor
  · rintro ⟨⟨ha,hb,hg⟩,hz⟩
    exact ⟨_,_,⟨ha,rfl⟩,⟨hb,rfl⟩,hg,hz⟩
  rintro ⟨_,_,⟨ha,rfl⟩,⟨hb,rfl⟩,hg,hz⟩
  exact ⟨⟨ha,hb,hg⟩,hz⟩

theorem value_unary (op : Unary) (a : Potential α) (ρ : α → ℝ) (z : ℝ) :
    (unary op a).Value ρ z ↔ ∃ x, a.Value ρ x ∧ op.guard x ∧ op.apply x = z := by
  constructor
  · rintro ⟨⟨ha,hg⟩,hz⟩
    exact ⟨_,⟨ha,rfl⟩,hg,hz⟩
  rintro ⟨_,⟨ha,rfl⟩,hg,hz⟩
  exact ⟨⟨ha,hg⟩,hz⟩

/-- Gate count, including each polynomial leaf and the output. -/
def size : Potential α → ℕ
  | .poly _ => 1
  | .bin _ a b => a.size + b.size + 1
  | .unary _ a => a.size + 1

theorem size_pos (p : Potential α) : 0 < p.size := by
  cases p <;> simp [size]

/-- Names of all gate outputs, in preorder. The left argument is
compiled before the right argument. -/
def aux (p : Potential α) := List.range p.size

theorem aux_nodup (p : Potential α) : p.aux.Nodup := List.nodup_range

def wire (j : ℕ) : Expr (α ⊕ ℕ) := .var (.inr j)

/-- A polynomial power with the input gate shared. -/
def power (x : Expr α) : ℕ → Expr α
  | 0 => 1
  | n+1 => power x n * x

theorem eval_power (x : Expr α) (ρ : α → ℝ) (n : ℕ) :
    (power x n).eval ρ = (x.eval ρ)^n := by
  induction n <;> simp_all [power,pow_succ]

def Binary.gate (op : Binary) (z x y : Expr α) : Formula α :=
  match op with
  | .add => .eq z (x+y)
  | .sub => .eq z (x-y)
  | .mul => .eq z (x*y)
  | .div => .and (.not (.eq y 0)) (.eq (z*y) x)

def Unary.gate (op : Unary) (z x : Expr α) : Formula α :=
  match op with
  | .pow n => .eq z (power x n)
  | .sqrt => .and (.le 0 x) (.and (.le 0 z) (.eq (z*z) x))

theorem Binary.gate_iff (op : Binary) (z x y : Expr α) (ρ : α → ℝ) :
    (op.gate z x y).Holds ρ ↔
      op.guard (y.eval ρ) ∧ z.eval ρ = op.apply (x.eval ρ) (y.eval ρ) := by
  cases op <;> simp [gate,guard,apply]
  intro h
  exact (eq_div_iff h).symm

theorem Unary.gate_iff (op : Unary) (z x : Expr α) (ρ : α → ℝ) :
    (op.gate z x).Holds ρ ↔
      op.guard (x.eval ρ) ∧ z.eval ρ = op.apply (x.eval ρ) := by
  cases op with
  | pow n => simp [gate,guard,apply,eval_power]
  | sqrt =>
    simp only [gate,Formula.Holds,Expr.eval_ofNat,Nat.cast_zero,Expr.eval_mul,
      guard,apply]
    refine and_congr_right fun h => ?_
    constructor
    · rintro ⟨hz,he⟩
      rw [← pow_two] at he
      exact (Real.sqrt_sq hz).symm.trans (congrArg Real.sqrt he)
    intro hz
    rw [hz,← pow_two]
    exact ⟨Real.sqrt_nonneg _, Real.sq_sqrt h⟩

def graphAt : Potential α → ℕ → Formula (α ⊕ ℕ)
  | .poly e, k => .eq (wire k) (e.rename Sum.inl)
  | .unary op a, k =>
    .and (a.graphAt (k+1)) (op.gate (wire k) (wire (k+1)))
  | .bin op a b, k =>
    .and (a.graphAt (k+1)) (.and (b.graphAt (k+1+a.size))
      (op.gate (wire k) (wire (k+1)) (wire (k+1+a.size))))

def graph (p : Potential α) := p.graphAt 0

def output (_p : Potential α) : Expr (α ⊕ ℕ) := wire 0

assert_kernel_only Binary.gate_iff
assert_kernel_only Unary.gate_iff
assert_kernel_only Value.unique
assert_kernel_only value_poly
assert_kernel_only value_bin
assert_kernel_only value_unary

end Potential
end TetraStereo.Combinatorics.Universal
