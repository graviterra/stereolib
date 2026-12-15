import TetraStereo.Combinatorics.UniversalOrbitTensorPick
import TetraStereo.Combinatorics.UniversalEnergyScaleSyntax
import TetraStereo.Combinatorics.UniversalJoin

/-!
# Compiling one-dimensional intrinsic choice

A new copy of Unit on the left introduces a fresh scalar binder.
Every existing variable shifts to the right without identifying
coordinates. The filler name for projection is arbitrary.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
open Energy.Scale
variable {α : Type}

namespace Binder
abbrev Name (α : Type) := Unit ⊕ α

def tip : Name α := Sum.inl ()
def here : Expr (Name α) := .var tip

def nextE (e : Expr α) : Expr (Name α) := e.rename Sum.inr

def liftF (f : Formula (Name α)) : Formula (Name (Name α)) :=
  f.rename (Sum.map id Sum.inr)

def halfF (f : Formula (Name α)) : Formula (Name α) :=
  (Formula.le 0 here).and f

def reflectF (f : Formula (Name α)) : Formula (Name α) :=
  Join.substF (Sum.elim (fun _ => -here) (fun i => .var (.inr i))) f

variable [DecidableEq α] (i : α)

def anyR (f : Formula (Name α)) := someF [()] i f

def allR (f : Formula (Name α)) := everyF [()] i f

def lowerF (f : Formula (Name α)) (e : Expr α) :=
  allR i (f.imp (.le (nextE e) here))

def upperF (f : Formula (Name α)) (e : Expr α) :=
  allR i (f.imp (.le here (nextE e)))

def glbF (f : Formula (Name α)) (e : Expr α) :=
  (lowerF i f e).and (allR i ((lowerF tip (liftF f) here).imp (.le here (nextE e))))

def lubF (f : Formula (Name α)) (e : Expr α) :=
  (upperF i f e).and (allR i ((upperF tip (liftF f) here).imp (.le (nextE e) here)))

def reachF (f : Formula (Name α)) (a : Expr α) : Formula (Name α) :=
  (Formula.le here (nextE a + 1)).and (allR tip
    ((Formula.lt (nextE (nextE a)) here).imp ((Formula.lt here (nextE here)).imp (liftF f))))

def midpointF (f : Formula (Name α)) (a e : Expr α) :=
  anyR i ((lubF tip (liftF (reachF f a)) here).and
    ((Formula.lt (nextE a) here).and (.eq (nextE e) (Expr.rat (1/2) * (nextE a + here)))))

def firstF (f : Formula (Name α)) (e : Expr α) :=
  anyR i ((glbF tip (liftF (halfF f)) here).and
    ((f.and (.eq (nextE e) here)).or
      (f.not.and (midpointF tip (liftF f) here (nextE e)))))
end Binder

open Binder
def pickF [DecidableEq α] (i : α) (f : Formula (Unit ⊕ α)) (e : Expr α) : Formula α :=
  let nonneg := anyR i (halfF f)
  (nonneg.and (firstF i f e)).or (nonneg.not.and (firstF i (reflectF f) (-e)))

namespace Binder

def push (x : α → ℝ) (u : ℝ) : Name α → ℝ := Sum.elim (fun _ => u) x

def sectionAt (f : Formula (Name α)) (x : α → ℝ) := {u | f.Holds (push x u)}

theorem eval_here (x : α → ℝ) (u : ℝ) : here.eval (push x u) = u := rfl

theorem eval_next (e : Expr α) (x : α → ℝ) (u : ℝ) :
    (nextE e).eval (push x u) = e.eval x := by
  rw [nextE,Expr.eval_rename]
  rfl

theorem section_lift (f : Formula (Name α)) (x : α → ℝ) (u : ℝ) :
    sectionAt (liftF f) (push x u) = sectionAt f x := by
  ext t
  simp only [sectionAt,Set.mem_setOf_eq,liftF,Formula.holds_rename]
  have e : push (push x u) t ∘ Sum.map id Sum.inr = push x t := by
    funext i
    cases i <;> rfl
  rw [e]

theorem section_half (f : Formula (Name α)) (x : α → ℝ) :
    sectionAt (halfF f) x = half (sectionAt f x) := by
  ext t
  simp only [sectionAt,Set.mem_setOf_eq,halfF,half,Formula.Holds,Expr.eval_ofNat,
    Nat.cast_zero,eval_here]

theorem section_reflect (f : Formula (Name α)) (x : α → ℝ) :
    sectionAt (reflectF f) x = reflected (sectionAt f x) := by
  ext t
  simp only [sectionAt,Set.mem_setOf_eq,reflectF,reflected,Join.holds_substF]
  have eq : (fun j => (Sum.elim (fun _ : Unit => -here)
      (fun i : α => Expr.var (.inr i)) j).eval (push x t)) = push x (-t) := by
    funext j
    cases j
    · exact Expr.eval_neg _ _
    rfl
  rw [eq]

variable [DecidableEq α] (i : α) (f : Formula (Name α)) (e : Expr α) (x : α → ℝ)

theorem anyR_iff : (anyR i f).Holds x ↔ ∃ u, f.Holds (push x u) := by
  rw [anyR,someF_iff _ (by simp)]
  exact ⟨fun ⟨v,h⟩ => ⟨v (),h⟩,fun ⟨u,h⟩ => ⟨fun _ => u,h⟩⟩

theorem allR_iff : (allR i f).Holds x ↔ ∀ u, f.Holds (push x u) := by
  rw [allR,everyF_iff _ (by simp)]
  exact ⟨fun h u => h (fun _ => u),fun h v => h (v ())⟩

theorem lowerF_iff : (lowerF i f e).Holds x ↔ e.eval x ∈ lowerBounds (sectionAt f x) := by
  simp only [lowerF,allR_iff,Formula.holds_imp,Formula.Holds,eval_here,eval_next]
  rfl

theorem upperF_iff : (upperF i f e).Holds x ↔ e.eval x ∈ upperBounds (sectionAt f x) := by
  simp only [upperF,allR_iff,Formula.holds_imp,Formula.Holds,eval_here,eval_next]
  rfl

theorem glbF_iff : (glbF i f e).Holds x ↔ IsGLB (sectionAt f x) (e.eval x) := by
  simp only [glbF,allR_iff,Formula.holds_imp,Formula.Holds,lowerF_iff,
    section_lift,eval_here,eval_next]
  rfl

theorem lubF_iff : (lubF i f e).Holds x ↔ IsLUB (sectionAt f x) (e.eval x) := by
  simp only [lubF,allR_iff,Formula.holds_imp,Formula.Holds,upperF_iff,
    section_lift,eval_here,eval_next]
  rfl

theorem section_reach : sectionAt (reachF f e) x = reach (sectionAt f x) (e.eval x) := by
  ext u
  change (reachF f e).Holds (push x u) ↔ _
  simp only [reachF,allR_iff,Formula.holds_imp,Formula.Holds,eval_here,eval_next,
    Expr.eval_add,Expr.eval_ofNat,Nat.cast_one]
  have e' (v) : (liftF f).Holds (push (push x u) v) ↔ v ∈ sectionAt f x :=
    (Set.ext_iff.mp (section_lift f x u)) v
  simp only [e',reach,Set.mem_setOf_eq]

theorem midpointF_iff (a : Expr α) :
    (midpointF i f a e).Holds x ↔
      ∃ b, IsLUB (reach (sectionAt f x) (a.eval x)) b ∧
        a.eval x < b ∧ e.eval x = (a.eval x+b)/2 := by
  simp only [midpointF,anyR_iff,lubF_iff,Formula.Holds,section_lift,section_reach,
    eval_here,eval_next,Expr.eval,Rat.cast_div,
    Rat.cast_one,Rat.cast_ofNat]
  have eq (p : ℝ) : 1/2 * p = p/2 := by ring
  simp only [eq]

theorem firstF_iff : (firstF i f e).Holds x ↔ First (sectionAt f x) (e.eval x) := by
  simp only [firstF,anyR_iff,Formula.Holds,glbF_iff,section_lift,section_half,
    eval_here,eval_next,midpointF_iff,First]
  rfl

theorem nonneg_iff : (anyR i (halfF f)).Holds x ↔ (half (sectionAt f x)).Nonempty := by
  rw [anyR_iff,← section_half]
  rfl

assert_kernel_only section_lift
assert_kernel_only section_half
assert_kernel_only section_reflect
assert_kernel_only anyR_iff
assert_kernel_only allR_iff
assert_kernel_only lowerF_iff
assert_kernel_only upperF_iff
assert_kernel_only glbF_iff
assert_kernel_only lubF_iff
assert_kernel_only section_reach
assert_kernel_only midpointF_iff
assert_kernel_only firstF_iff
assert_kernel_only nonneg_iff
end Binder

theorem pickF_iff [DecidableEq α] (i : α) (f : Formula (Unit ⊕ α)) (e : Expr α)
    (x : α → ℝ) :
    (pickF i f e).Holds x ↔ Pick {t : ℝ | f.Holds (Sum.elim (fun _ => t) x)} (e.eval x) := by
  simp only [pickF,Formula.Holds,nonneg_iff,firstF_iff,section_reflect,Expr.eval_neg]
  rfl

assert_kernel_only pickF_iff
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
