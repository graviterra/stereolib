import TetraStereo.Combinatorics.UniversalBranch
import TetraStereo.Combinatorics.UniversalPoly

/-!
# Evaluate constant coefficients before constructing decision trees

In particular, when eliminating the last remaining variable we only
need the branch selected by an exact rational comparison. The two
continuations are delayed until their guards have been simplified.
-/
namespace TetraStereo.Combinatorics.Universal
variable {α β : Type}

def Expr.value? : Expr α → Option ℚ
  | .var _ => none
  | .rat q => some q
  | .add a b => do return (← a.value?) + (← b.value?)
  | .sub a b => do return (← a.value?) - (← b.value?)
  | .mul a b => do return (← a.value?) * (← b.value?)

theorem Expr.value_spec (ρ : α → ℝ) (e : Expr α) (q : ℚ) (h : e.value? = some q) :
    e.eval ρ = q := by
  induction e generalizing q with
  | var => contradiction
  | rat => simp_all [value?]
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    cases hx : a.value? <;> cases hy : b.value? <;> simp [value?,hx,hy] at h
    subst q; simp [ha _ hx,hb _ hy]

def Expr.pack (e : Expr α) : Expr α :=
  match e.value? with
  | none => e
  | some q => .rat q

@[simp] theorem Expr.eval_pack (ρ : α → ℝ) (e : Expr α) : (e.pack).eval ρ = e.eval ρ := by
  unfold pack
  split
  · rfl
  next q h => exact (value_spec ρ e q h).symm

def UP.pack (p : UP α) : UP α := p.map Expr.pack
@[simp] theorem UP.pack_length (p : UP α) : (pack p).length = p.length := by simp [pack]

@[simp] theorem UP.spec_pack (ρ : α → ℝ) (p : UP α) : spec ρ (pack p) = spec ρ p := by
  induction p <;> simp_all [pack]

def Branch.guardZero (e : Expr α) (yes no : Unit → Branch α β) : Branch α β :=
  match e.value? with
  | none => .fork (.eq e 0) (yes ()) (no ())
  | some q => if q = 0 then yes () else no ()

open Classical in
theorem Branch.read_guardZero (ρ : α → ℝ) (e : Expr α) (yes no : Unit → Branch α β) :
    (guardZero e yes no).read ρ =
      if e.eval ρ = 0 then (yes ()).read ρ else (no ()).read ρ := by
  unfold guardZero
  split
  · simp [read]
  next q h =>
    rw [Expr.value_spec ρ e q h]
    by_cases hq : q = 0 <;> simp [hq]

def Branch.staticSign (e : Expr α) : Branch α ℤ :=
  match e.value? with
  | none => signOf e
  | some q => .leaf (if q < 0 then -1 else if 0 < q then 1 else 0)

@[simp] theorem Branch.read_staticSign (ρ : α → ℝ) (e : Expr α) :
    (staticSign e).read ρ = sign (e.eval ρ) := by
  unfold staticSign
  split
  · exact read_signOf ..
  next q h => simp [Expr.value_spec ρ e q h,sign]

assert_kernel_only UP.spec_pack
assert_kernel_only Branch.read_guardZero
assert_kernel_only Branch.read_staticSign
end TetraStereo.Combinatorics.Universal
