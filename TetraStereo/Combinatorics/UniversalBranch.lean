import TetraStereo.Combinatorics.UniversalSyntax
import TetraStereo.Combinatorics.UniversalSign

/-!
# Branching on parameter conditions

Finite decision trees let leading coefficients vanish on arbitrary
parameter sets. Elimination outputs ordinary polynomial tests again.
-/
namespace TetraStereo.Combinatorics.Universal

inductive Branch (α β : Type) where
  | leaf (value : β)
  | fork (guard : Formula α) (yes no : Branch α β)

namespace Branch
variable {α β γ δ : Type}

open Classical in
noncomputable def read (ρ : α → ℝ) : Branch α β → β
  | .leaf v => v
  | .fork g a b => if g.Holds ρ then read ρ a else read ρ b

def bind (t : Branch α β) (f : β → Branch α γ) : Branch α γ :=
  match t with
  | .leaf x => f x
  | .fork g a b => .fork g (bind a f) (bind b f)

def combine (f : β → γ → δ) (a : Branch α β) (b : Branch α γ) :=
  a.bind (fun x => b.bind fun y => .leaf (f x y))

def choose (p : β → Formula α) : Branch α β → Formula α
  | .leaf v => p v
  | .fork g a b => .or (.and g (choose p a)) (.and (.not g) (choose p b))

def signOf (x : Expr α) : Branch α ℤ :=
  .fork (.lt x 0) (.leaf (-1)) (.fork (.lt 0 x) (.leaf 1) (.leaf 0))

variable (ρ : α → ℝ)

@[simp] theorem read_leaf (x : β) : (leaf x : Branch α β).read ρ = x := rfl

@[simp] theorem read_bind (t : Branch α β) (f : β → Branch α γ) :
    (t.bind f).read ρ = (f (t.read ρ)).read ρ := by
  induction t with
  | leaf => rfl
  | fork g a b ha hb => simp only [bind,read,ha,hb]; split <;> rfl

@[simp] theorem read_combine (f : β → γ → δ) (a : Branch α β) (b : Branch α γ) :
    (combine f a b).read ρ = f (a.read ρ) (b.read ρ) := by simp [combine]

@[simp] theorem holds_choose (p : β → Formula α) (t : Branch α β) :
    (t.choose p).Holds ρ ↔ (p (t.read ρ)).Holds ρ := by
  induction t with
  | leaf => rfl
  | fork g a b ha hb =>
    simp only [choose,Formula.Holds,ha,hb,read]
    split <;> tauto

@[simp] theorem read_signOf (x : Expr α) : (signOf x).read ρ = sign (x.eval ρ) := by
  simp [signOf,read,sign]

assert_kernel_only read_combine
assert_kernel_only holds_choose

end Branch
end TetraStereo.Combinatorics.Universal
