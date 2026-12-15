import TetraStereo.Combinatorics.UniversalEnergyCompact
import TetraStereo.Combinatorics.UniversalEnergyScaleMeterBasic

/-!
# Work for compactness and endpoint feasibility

The compactness check builds both the closedness and the boundedness
test. It then evaluates the entire conjunction. Endpoint feasibility
uses one dummy label in a separate summand so that it also works for an
empty coordinate type. The rational assignment is supplied as a lookup
table, with one local read per encountered variable.
-/
namespace TetraStereo.Combinatorics.Universal.Energy.Scale
open HexagonCage.Runtime Universal.Work

variable {α : Type} [DecidableEq α] (xs : List α) (D : Formula α) (p : Potential α) (a : ℚ)

def boundedFM : Meter (Formula Unit) :=
  let origin : α → α ⊕ (Unit ⊕ Unit) := fun _ => .inr (.inr ())
  let test := ltFM xs Sum.inl origin (.var (.inr (.inl ())))
  let body := (memFM D p a Sum.inl (.inr (.inr ()))).both test Formula.imp
  let all := body.next (everyFM xs (.inr ()))
  (all.localOp (Formula.and (.lt 0 (.var (.inl ()))))).next (someFM [()] ())

def boundedCost :=
  let origin : α → α ⊕ (Unit ⊕ Unit) := fun _ => .inr (.inr ())
  let body := (memF D p a Sum.inl (.inr (.inr ()))).imp
    (ltF xs Sum.inl origin (.var (.inr (.inl ()))))
  let outer := Formula.and (.lt 0 (.var (.inl ()))) (everyF xs (.inr ()) body)
  memCost D p a (Sum.inl : α → α ⊕ (Unit ⊕ Unit)) + loop xs.length 1 + 1 +
    everyCost xs body + 1 + 1 + someCost [()] outer + 1

@[simp] theorem boundedFM_out : (boundedFM xs D p a).out = boundedF xs D p a := by
  simp only [boundedFM,Meter.next,Meter.both,Meter.localOp,ltFM_out,memFM_out,
    everyFM_out,someFM_out,boundedF]

theorem boundedFM_steps : (boundedFM xs D p a).steps = boundedCost xs D p a := by
  simp only [boundedFM,Meter.next,Meter.both,Meter.localOp,ltFM_out,ltFM_steps,
    memFM_out,memFM_steps,everyFM_out,everyFM_steps,someFM_steps,boundedCost]

def closedFM : Meter (Formula Unit) :=
  let centre : α → α ⊕ (Unit ⊕ (α ⊕ Unit)) := Sum.inr ∘ Sum.inr ∘ Sum.inl
  let test := ltFM xs centre Sum.inl (.var (.inr (.inl ())))
  let body := (memFM D p a Sum.inl (.inr (.inr (.inr ())))).both test fun m t => m.imp t.not
  let all := body.next (everyFM xs (.inr (.inr ())))
  let ex := (all.localOp (Formula.and (.lt 0 (.var (.inl ()))))).next (someFM [()] (.inr ()))
  ((memFM D p a Sum.inl (.inr ())).both ex fun m f => m.not.imp f).next (everyFM xs ())

def closedCost :=
  let centre : α → α ⊕ (Unit ⊕ (α ⊕ Unit)) := Sum.inr ∘ Sum.inr ∘ Sum.inl
  let body := (memF D p a Sum.inl (.inr (.inr (.inr ())))).imp
    (ltF xs centre Sum.inl (.var (.inr (.inl ())))).not
  let inner := Formula.and (.lt 0 (.var (.inl ()))) (everyF xs (.inr (.inr ())) body)
  let outer := (memF D p a Sum.inl (.inr ())).not.imp (someF [()] (.inr ()) inner)
  let localCost := memCost D p a (Sum.inl : α → α ⊕ (Unit ⊕ (α ⊕ Unit))) +
    loop xs.length 1 + 1 + everyCost xs body + 1 + 1 + someCost [()] inner + 1
  memCost D p a (Sum.inl : α → α ⊕ Unit) + localCost + 1 + everyCost xs outer + 1

@[simp] theorem closedFM_out : (closedFM xs D p a).out = closedF xs D p a := by
  simp only [closedFM,Meter.next,Meter.both,Meter.localOp,ltFM_out,memFM_out,
    everyFM_out,someFM_out,closedF]

theorem closedFM_steps : (closedFM xs D p a).steps = closedCost xs D p a := by
  simp only [closedFM,Meter.next,Meter.both,Meter.localOp,ltFM_out,ltFM_steps,
    memFM_out,memFM_steps,everyFM_out,everyFM_steps,someFM_out,someFM_steps,closedCost]

def compactCheckM : Meter Bool :=
  ((closedFM xs D p a).both (boundedFM xs D p a) Formula.and).next (checkM (fun _ => 0))

def compactCost :=
  closedCost xs D p a + boundedCost xs D p a + 1 +
    formulaNodes ((closedF xs D p a).and (boundedF xs D p a)) + 1

@[simp] theorem compactCheckM_out : (compactCheckM xs D p a).out = compactCheck xs D p a := by
  simp only [compactCheckM,Meter.next,Meter.both,closedFM_out,boundedFM_out,checkM_out,compactCheck]

theorem compactCheckM_steps : (compactCheckM xs D p a).steps = compactCost xs D p a := by
  simp only [compactCheckM,Meter.next,Meter.both,closedFM_out,boundedFM_out,
    closedFM_steps,boundedFM_steps,checkM_steps,compactCost]

theorem compactCheckM_spec [Fintype α] (full : ∀ i, i ∈ xs) :
    ((compactCheckM xs D p a).out = true ↔ IsCompact (below D p a)) ∧
      (compactCheckM xs D p a).steps = compactCost xs D p a :=
  ⟨by rw [compactCheckM_out,compactCheck_iff xs D p a full],compactCheckM_steps xs D p a⟩

variable (x : α → ℚ)

def feasible : Bool :=
  (memF D p a (Sum.inr : α → Unit ⊕ α) (.inl ())).check (Sum.elim (fun _ => 0) x)

theorem feasible_iff : feasible D p a x = true ↔ realPoint x ∈ below D p a := by
  rw [feasible,Formula.check_iff,memF_iff]
  rfl

def feasibleM : Meter Bool :=
  (memFM D p a (Sum.inr : α → Unit ⊕ α) (.inl ())).next (checkM (Sum.elim (fun _ => 0) x))

def feasibleCost :=
  memCost D p a (Sum.inr : α → Unit ⊕ α) +
    formulaNodes (memF D p a (Sum.inr : α → Unit ⊕ α) (.inl ())) + 1

@[simp] theorem feasibleM_out : (feasibleM D p a x).out = feasible D p a x := by
  simp only [feasibleM,Meter.next,memFM_out,checkM_out,feasible]

theorem feasibleM_steps : (feasibleM D p a x).steps = feasibleCost D p a := by
  simp only [feasibleM,Meter.next,memFM_out,memFM_steps,checkM_steps,feasibleCost]

theorem feasibleM_spec :
    ((feasibleM D p a x).out = true ↔ realPoint x ∈ below D p a) ∧
      (feasibleM D p a x).steps = feasibleCost D p a :=
  ⟨by rw [feasibleM_out,feasible_iff],feasibleM_steps D p a x⟩

assert_kernel_only boundedFM_out
assert_kernel_only boundedFM_steps
assert_kernel_only closedFM_out
assert_kernel_only closedFM_steps
assert_kernel_only compactCheckM_out
assert_kernel_only compactCheckM_steps
assert_kernel_only compactCheckM_spec
assert_kernel_only feasible_iff
assert_kernel_only feasibleM_out
assert_kernel_only feasibleM_steps
assert_kernel_only feasibleM_spec

end TetraStereo.Combinatorics.Universal.Energy.Scale
