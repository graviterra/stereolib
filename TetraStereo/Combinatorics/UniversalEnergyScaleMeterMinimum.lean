import TetraStereo.Combinatorics.UniversalEnergyScaleMin
import TetraStereo.Combinatorics.UniversalEnergyScaleMeterBasic

/-!
# Work for testing local minimum distances

The test first eliminates the full challenger coordinates, then a
witnessed neighbourhood radius, and finally the putative minimizer.
Each block cost refers to its own input formula, including the actual
eliminated results of inner blocks.
-/
namespace TetraStereo.Combinatorics.Universal.Energy.Scale
open HexagonCage.Runtime

variable {α σ : Type} [DecidableEq α] [DecidableEq σ]
  (xs : List α) (D : Formula α) (p : Potential α) (a : ℚ)

section Challenger
variable (c w : α → σ) (r s : σ)

def safeFM : Meter (Formula σ) :=
  let nearby := ltFM xs (Sum.inr ∘ w) Sum.inl (.var (.inr s))
  let lower := ltFM xs (Sum.inr ∘ c) Sum.inl (.var (.inr r))
  let body := (memFM D p a Sum.inl (.inr r)).both
    (nearby.both lower fun n l => n.imp l.not) Formula.imp
  body.next (everyFM xs r)

def safeCost :=
  let body := (memF D p a Sum.inl (.inr r)).imp
    ((ltF xs (Sum.inr ∘ w) Sum.inl (.var (.inr s))).imp
      (ltF xs (Sum.inr ∘ c) Sum.inl (.var (.inr r))).not)
  let d := loop xs.length 1
  memCost D p a (Sum.inl : α → α ⊕ σ) + (d + d + 1) + 1 + everyCost xs body + 1

@[simp] theorem safeFM_out : (safeFM xs D p a c w r s).out = safeF xs D p a c w r s := by
  simp only [safeFM,Meter.next,Meter.both,memFM_out,ltFM_out,everyFM_out,safeF]

theorem safeFM_steps : (safeFM xs D p a c w r s).steps = safeCost xs D p a c w r s := by
  simp only [safeFM,Meter.next,Meter.both,memFM_out,memFM_steps,ltFM_out,
    ltFM_steps,everyFM_steps,safeCost]
end Challenger

variable (c : α → σ) (r : σ)

def localF : Formula (α ⊕ σ) :=
  someF [()] (.inr r) (.and (.lt 0 (.var (.inl ())))
    (safeF xs D p a (Sum.inr ∘ Sum.inr ∘ c) (Sum.inr ∘ Sum.inl)
      (.inr (.inr r)) (.inl ())))

def localFM : Meter (Formula (α ⊕ σ)) :=
  let sf := safeFM xs D p a (Sum.inr ∘ Sum.inr ∘ c) (Sum.inr ∘ Sum.inl)
    (.inr (.inr r)) (.inl ())
  (sf.localOp (Formula.and (.lt 0 (.var (.inl ()))))).next (someFM [()] (.inr r))

def localCost :=
  let body : Formula (Unit ⊕ (α ⊕ σ)) := .and (.lt 0 (.var (.inl ())))
    (safeF xs D p a (Sum.inr ∘ Sum.inr ∘ c) (Sum.inr ∘ Sum.inl) (.inr (.inr r)) (.inl ()))
  safeCost xs D p a (Sum.inr ∘ Sum.inr ∘ c) (Sum.inr ∘ Sum.inl) (.inr (.inr r)) (.inl ()) +
    1 + someCost [()] body + 1

@[simp] theorem localFM_out : (localFM xs D p a c r).out = localF xs D p a c r := by
  simp only [localFM,Meter.next,Meter.localOp,safeFM_out,someFM_out,localF]

theorem localFM_steps : (localFM xs D p a c r).steps = localCost xs D p a c r := by
  simp only [localFM,Meter.next,Meter.localOp,safeFM_out,safeFM_steps,someFM_steps,localCost]

def minimumFM : Meter (Formula σ) :=
  let near := leFM xs (Sum.inr ∘ c) Sum.inl (.var (.inr r))
  let closer := ltFM xs (Sum.inr ∘ c) Sum.inl (.var (.inr r))
  let loc := localFM xs D p a c r
  let atRadius := near.both (closer.both loc fun u f => u.not.and f) Formula.and
  ((memFM D p a Sum.inl (.inr r)).both atRadius Formula.and).next (someFM xs r)

def minimumCost :=
  let body : Formula (α ⊕ σ) := .and (memF D p a Sum.inl (.inr r))
    (.and (leF xs (Sum.inr ∘ c) Sum.inl (.var (.inr r)))
      (.and (ltF xs (Sum.inr ∘ c) Sum.inl (.var (.inr r))).not (localF xs D p a c r)))
  let d := loop xs.length 1
  memCost D p a (Sum.inl : α → α ⊕ σ) + (d + (d + localCost xs D p a c r + 1) + 1) + 1 +
    someCost xs body + 1

@[simp] theorem minimumFM_out : (minimumFM xs D p a c r).out = minimumF xs D p a c r := by
  simp only [minimumFM,Meter.next,Meter.both,memFM_out,ltFM_out,leFM_out,
    localFM_out,localF,someFM_out,minimumF]

theorem minimumFM_steps : (minimumFM xs D p a c r).steps = minimumCost xs D p a c r := by
  simp only [minimumFM,Meter.next,Meter.both,memFM_out,memFM_steps,ltFM_out,ltFM_steps,
    leFM_out,leFM_steps,localFM_out,localFM_steps,someFM_steps,minimumCost]

assert_kernel_only safeFM_out
assert_kernel_only safeFM_steps
assert_kernel_only localFM_out
assert_kernel_only localFM_steps
assert_kernel_only minimumFM_out
assert_kernel_only minimumFM_steps
end TetraStereo.Combinatorics.Universal.Energy.Scale
