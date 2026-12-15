import TetraStereo.Combinatorics.UniversalOrbitTensorProjection
import TetraStereo.Combinatorics.UniversalEnergyScaleMeterBasic

/-!
# Arithmetic costs for comparison of continuations and coordinate projection

The two tests use disjoint names for the copies they compare. Each
renaming traverses all syntax. The mismatch test shares its two renamed
formulas, then pays for all occurrences in the quantified formula.
Projection eliminates the entire supplied tuple in order.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut

open HexagonCage.Runtime Work Energy.Scale

variable {α β : Type}

def mismatchM (R : Formula (α ⊕ β)) : Meter (Formula (β ⊕ (α ⊕ α))) :=
  (renameFM (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl) R).both
    (renameFM (Sum.elim (Sum.inr ∘ Sum.inr) Sum.inl) R)
    fun A B => (A.and B.not).or (B.and A.not)

@[simp] theorem mismatchM_out (R : Formula (α ⊕ β)) :
    (mismatchM R).out = mismatch R := by
  simp only [mismatchM,Meter.both,renameFM_out,mismatch,sides]

theorem mismatchM_steps (R : Formula (α ⊕ β)) :
    (mismatchM R).steps = formulaNodes R + formulaNodes R + 1 := by
  simp only [mismatchM,Meter.both,renameFM_steps]

section Equivalence
variable [DecidableEq α] [DecidableEq β] (xs : List α) (ys : List β) (R : Formula (α ⊕ β))

def equivalentM : Meter (Formula (α ⊕ α)) :=
  (unitOp xs.head?).next fun
    | none => unitOp .top
    | some i => ((mismatchM R).next (someFM ys (.inl i))).localOp Formula.not

def equivalentCost :=
  1 + (match xs with
    | [] => 1
    | _::_ => formulaNodes R + formulaNodes R + 1 + someCost ys (mismatch R) + 1 + 1) + 1

@[simp] theorem equivalentM_out : (equivalentM xs ys R).out = equivalent xs ys R := by
  cases xs <;> simp [equivalentM,unitOp,Meter.next,Meter.localOp,equivalent]

theorem equivalentM_steps : (equivalentM xs ys R).steps = equivalentCost xs ys R := by
  cases xs <;> simp [equivalentM,unitOp,Meter.next,Meter.localOp,equivalentCost,
    mismatchM_steps,someFM_steps]

theorem equivalentM_spec (full : ∀ i, i ∈ xs) (allRight : ∀ j, j ∈ ys) :
    Compares (equivalentM xs ys R).out (future R) ∧
    (equivalentM xs ys R).steps = equivalentCost xs ys R :=
  ⟨by rw [equivalentM_out]; exact equivalent_iff full allRight R,equivalentM_steps ..⟩
end Equivalence

section Projection
variable [DecidableEq α] (xs : List α) (i : α) (E : Formula (α ⊕ α)) (f : Formula α)

def fibreM :=
  ((renameFM Sum.inl f).both (renameFM (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) E)
    fun g h => (g.and h).and (.eq (.var (.inl i)) (.var (.inr (.inl ())))))
    |>.next (someFM xs (Sum.inl ()))

def fibreCost := formulaNodes f + formulaNodes E + 1 + someCost xs (fibreBody i E f) + 1

@[simp] theorem fibreM_out : (fibreM xs i E f).out = fibre xs i E f := by
  simp only [fibreM,Meter.next,Meter.both,renameFM_out,someFM_out,fibre,fibreBody]

theorem fibreM_steps : (fibreM xs i E f).steps = fibreCost xs i E f := by
  simp only [fibreM,Meter.next,Meter.both,renameFM_out,renameFM_steps,
    someFM_steps,fibreCost,fibreBody]

theorem fibreM_spec (full : ∀ j, j ∈ xs) {B : Type} {code : (α → ℝ) → B} (h : Compares E code) :
    (∀ x t, (fibreM xs i E f).out.Holds (Sum.elim (fun _ => t) x) ↔
      t ∈ optionsAt code i f (code x)) ∧ (fibreM xs i E f).steps = fibreCost xs i E f :=
  ⟨by rw [fibreM_out]; exact fibre_iff full i h f,fibreM_steps ..⟩
end Projection

assert_kernel_only mismatchM_out
assert_kernel_only mismatchM_steps
assert_kernel_only equivalentM_out
assert_kernel_only equivalentM_steps
assert_kernel_only equivalentM_spec
assert_kernel_only fibreM_out
assert_kernel_only fibreM_steps
assert_kernel_only fibreM_spec

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
