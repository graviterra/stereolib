import TetraStereo.Combinatorics.UniversalEnergyScale
import TetraStereo.Combinatorics.UniversalEnergyScaleMeterMinimum

/-!
# End-to-end work for a proposed connectivity scale

A certificate trial quantifies over both ends of a short step. It
searches for a shared good ball whose own test quantifies over all
smaller positive distances. The final rational evaluation charges each
visited syntax node. This is the cost of one trial at a supplied scale,
without presupposing how many trials a scale search will need.
-/
namespace TetraStereo.Combinatorics.Universal.Energy.Scale
open HexagonCage.Runtime Universal.Work
variable {α σ : Type} [DecidableEq α] [DecidableEq σ]
  (xs : List α) (D : Formula α) (p : Potential α) (a : ℚ)

section Ball
variable (c : α → σ) (r : σ)

def goodFM : Meter (Formula σ) :=
  let mins := minimumFM xs D p a (Sum.inr ∘ c) (.inl ())
  let body := mins.localOp fun m =>
    ((.lt 0 (.var (.inl ())) : Formula (Unit ⊕ σ)).and
      (.lt (.var (.inl ())) (.var (.inr r)))).imp m.not
  (memFM D p a c r).both (body.next (everyFM [()] r)) fun f g =>
    .and f (.and (.lt 0 (.var r)) g)

def goodCost :=
  let body := ((.lt 0 (.var (.inl ())) : Formula (Unit ⊕ σ)).and
    (.lt (.var (.inl ())) (.var (.inr r)))).imp
      (minimumF xs D p a (Sum.inr ∘ c) (.inl ())).not
  memCost D p a c + (minimumCost xs D p a (Sum.inr ∘ c) (.inl ()) + 1 +
    everyCost [()] body + 1) + 1

@[simp] theorem goodFM_out : (goodFM xs D p a c r).out = goodF xs D p a c r := by
  simp only [goodFM,Meter.both,Meter.next,Meter.localOp,memFM_out,minimumFM_out,
    everyFM_out,goodF]

theorem goodFM_steps : (goodFM xs D p a c r).steps = goodCost xs D p a c r := by
  simp only [goodFM,Meter.both,Meter.next,Meter.localOp,memFM_steps,minimumFM_steps,
    minimumFM_out,everyFM_steps,goodCost]
end Ball

section Shared
variable (u v : α → σ) (t : σ)

def sharedFM : Meter (Formula σ) :=
  let close (w : α → σ) := ltFM xs (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ w)
    (.var (.inl ()))
  let ball := goodFM xs D p a (Sum.inr ∘ Sum.inl) (.inl ())
  let body := ball.both ((close u).both (close v) Formula.and) Formula.and
  (body.next (someFM [()] (.inr t))).next (someFM xs t)

def sharedCost :=
  let close (w : α → σ) := ltF xs (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ w)
    (.var (.inl ()))
  let body : Formula (Unit ⊕ (α ⊕ σ)) :=
    .and (goodF xs D p a (Sum.inr ∘ Sum.inl) (.inl ())) (.and (close u) (close v))
  let ballCost := goodCost xs D p a (Sum.inr ∘ Sum.inl : α → Unit ⊕ (α ⊕ σ)) (.inl ())
  let d := loop xs.length 1
  ballCost + (d + d + 1) + 1 + someCost [()] body + 1 +
    someCost xs (someF [()] (.inr t) body) + 1

@[simp] theorem sharedFM_out : (sharedFM xs D p a u v t).out = sharedF xs D p a u v t := by
  simp only [sharedFM,Meter.both,Meter.next,goodFM_out,ltFM_out,someFM_out,sharedF]

theorem sharedFM_steps : (sharedFM xs D p a u v t).steps = sharedCost xs D p a u v t := by
  simp only [sharedFM,Meter.both,Meter.next,goodFM_steps,ltFM_steps,goodFM_out,
    ltFM_out,someFM_steps,someFM_out,sharedCost]
end Shared

variable (ε : ℚ)

def uniformFM : Meter (Formula Unit) :=
  let u : α → α ⊕ (α ⊕ Unit) := Sum.inr ∘ Sum.inl
  let v : α → α ⊕ (α ⊕ Unit) := Sum.inl
  let t : α ⊕ (α ⊕ Unit) := .inr (.inr ())
  let close := ltFM xs u v (.rat (2*ε))
  let pair := close.both (sharedFM xs D p a u v t) Formula.imp
  let body := (memFM D p a u t).both ((memFM D p a v t).both pair Formula.imp) Formula.imp
  (body.next (everyFM xs (.inr ()))).next (everyFM xs ())

def uniformCost :=
  let u : α → α ⊕ (α ⊕ Unit) := Sum.inr ∘ Sum.inl
  let v : α → α ⊕ (α ⊕ Unit) := Sum.inl
  let t : α ⊕ (α ⊕ Unit) := .inr (.inr ())
  let body := (memF D p a u t).imp ((memF D p a v t).imp
    ((ltF xs u v (.rat (2*ε))).imp (sharedF xs D p a u v t)))
  let pairCost := loop xs.length 1 + sharedCost xs D p a u v t + 1
  memCost D p a u + (memCost D p a v + pairCost + 1) + 1 +
    everyCost xs body + 1 + everyCost xs (everyF xs (.inr ()) body) + 1

@[simp] theorem uniformFM_out : (uniformFM xs D p a ε).out = uniformF xs D p a ε := by
  simp only [uniformFM,Meter.both,Meter.next,memFM_out,ltFM_out,sharedFM_out,
    everyFM_out,uniformF]

theorem uniformFM_steps : (uniformFM xs D p a ε).steps = uniformCost xs D p a ε := by
  simp only [uniformFM,Meter.both,Meter.next,memFM_out,memFM_steps,ltFM_out,ltFM_steps,
    sharedFM_out,sharedFM_steps,everyFM_out,everyFM_steps,uniformCost]

def certM : Meter Bool := (uniformFM xs D p a ε).next (checkM (fun _ => 0))

def certCost := uniformCost xs D p a ε + formulaNodes (uniformF xs D p a ε) + 1

@[simp] theorem certM_out : (certM xs D p a ε).out = cert xs D p a ε := by
  simp only [certM,Meter.next,checkM_out,uniformFM_out,cert]

theorem certM_steps : (certM xs D p a ε).steps = certCost xs D p a ε := by
  simp only [certM,Meter.next,checkM_steps,uniformFM_out,uniformFM_steps,certCost]

theorem certM_spec [Fintype α] (full : ∀ i, i ∈ xs) (ε : ℚ) (he : 0 < ε) :
    ((certM xs D p a ε).out = true ↔ Reliable (below D p a) ε) ∧
      (certM xs D p a ε).steps = certCost xs D p a ε :=
  ⟨by rw [certM_out,cert_iff xs D p a full ε he],certM_steps xs D p a ε⟩

assert_kernel_only goodFM_out
assert_kernel_only goodFM_steps
assert_kernel_only sharedFM_out
assert_kernel_only sharedFM_steps
assert_kernel_only uniformFM_out
assert_kernel_only uniformFM_steps
assert_kernel_only certM_out
assert_kernel_only certM_steps
assert_kernel_only certM_spec

end TetraStereo.Combinatorics.Universal.Energy.Scale
