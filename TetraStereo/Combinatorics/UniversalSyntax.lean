import TetraStereo.Combinatorics.HexagonStrip

/-!
# Polynomial constraints for a common spatial realization

A variable denotes one real scalar. Reusing its name in different
local conditions shares exactly that scalar. All literals are rational.
-/

namespace TetraStereo.Combinatorics.Universal

open HexagonStrip

inductive Expr (α : Type) where
  | var (i : α)
  | rat (q : ℚ)
  | add (x y : Expr α)
  | sub (x y : Expr α)
  | mul (x y : Expr α)
  deriving Repr, DecidableEq

variable {α ι : Type}

instance : Add (Expr α) := ⟨Expr.add⟩
instance : Sub (Expr α) := ⟨Expr.sub⟩
instance : Mul (Expr α) := ⟨Expr.mul⟩
instance : OfNat (Expr α) n := ⟨.rat n⟩
instance : Neg (Expr α) := ⟨fun a => 0-a⟩

@[simp] noncomputable def Expr.eval (ρ : α → ℝ) : Expr α → ℝ
  | var i => ρ i
  | rat q => q
  | add a b => a.eval ρ + b.eval ρ
  | sub a b => a.eval ρ - b.eval ρ
  | mul a b => a.eval ρ * b.eval ρ

variable (ρ : α → ℝ)

@[simp] theorem Expr.eval_add (a b : Expr α) : (a+b).eval ρ = a.eval ρ + b.eval ρ := rfl
@[simp] theorem Expr.eval_sub (a b : Expr α) : (a-b).eval ρ = a.eval ρ - b.eval ρ := rfl
@[simp] theorem Expr.eval_mul (a b : Expr α) : (a*b).eval ρ = a.eval ρ * b.eval ρ := rfl
@[simp] theorem Expr.eval_neg (a : Expr α) : (-a).eval ρ = -a.eval ρ := by
  change (↑(0:ℚ) : ℝ) - a.eval ρ = _
  simp
@[simp] theorem Expr.eval_ofNat (n : ℕ) : (ofNat(n) : Expr α).eval ρ = (n:ℝ) := by
  change ((n:ℚ):ℝ) = _
  norm_cast

inductive Formula (α : Type) where
  | top
  | bot
  | lt (x y : Expr α)
  | le (x y : Expr α)
  | eq (x y : Expr α)
  | and (a b : Formula α)
  | or (a b : Formula α)
  | not (a : Formula α)
  deriving Repr, DecidableEq

@[simp] def Formula.Holds (ρ : α → ℝ) : Formula α → Prop
  | top => True
  | bot => False
  | lt x y => x.eval ρ < y.eval ρ
  | le x y => x.eval ρ ≤ y.eval ρ
  | eq x y => x.eval ρ = y.eval ρ
  | and a b => a.Holds ρ ∧ b.Holds ρ
  | or a b => a.Holds ρ ∨ b.Holds ρ
  | not a => ¬ a.Holds ρ

def Formula.imp (x y : Formula α) := x.not.or y

def Formula.all (xs : List ι) (f : ι → Formula α) : Formula α :=
  xs.foldr (fun i t => (f i).and t) .top

def Formula.any (xs : List ι) (f : ι → Formula α) : Formula α :=
  xs.foldr (fun i t => (f i).or t) .bot

@[simp] theorem Formula.holds_imp (x y : Formula α) :
    (x.imp y).Holds ρ ↔ (x.Holds ρ → y.Holds ρ) := by
  simp only [imp,Holds]; tauto

@[simp] theorem Formula.holds_all (xs : List ι) (f : ι → Formula α) :
    (all xs f).Holds ρ ↔ ∀ i ∈ xs, (f i).Holds ρ := by
  induction xs with
  | nil => simp [all]
  | cons i xs ih =>
    rw [show all (i::xs) f = (f i).and (all xs f) by rfl, Holds,ih]
    simp

@[simp] theorem Formula.holds_any (xs : List ι) (f : ι → Formula α) :
    (any xs f).Holds ρ ↔ ∃ i ∈ xs, (f i).Holds ρ := by
  induction xs with
  | nil => simp [any]
  | cons i xs ih =>
    rw [show any (i::xs) f = (f i).or (any xs f) by rfl, Holds,ih]
    simp

abbrev Vec (α : Type) := Fin 3 → Expr α

noncomputable def Vec.realize (v : Vec α) : V := WithLp.toLp 2 (fun j => (v j).eval ρ)

@[simp] theorem Vec.realize_apply (v : Vec α) (i : Fin 3) :
    realize ρ v i = (v i).eval ρ := rfl

def Formula.Sat (f : Formula α) : Prop := ∃ a, f.Holds a

assert_kernel_only Formula.holds_all
assert_kernel_only Formula.holds_any

end TetraStereo.Combinatorics.Universal
