import TetraStereo.Combinatorics.UniversalMolClarLoopMoments

/-! # Two observables on four right sites

In both tests the only flipped sites are R9 and R13. The first
word measures X9 Y13 Z10. The second measures X9 X13 Z10 Z14.
The four right sites form a lozenge in the triangular sublattice.
-/
namespace TetraStereo.Clar.Circle
open Finset Quantum Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

def test (b : Bool) : Quantum.Word Position :=
  Sum.elim (fun _ => one) (fun i =>
    if i = 9 then X else if i = 13 then (if b then X else Y) else
    if i = 10 then Z else if i = 14 ∧ b then Z else one)

def patch : Finset Position := {.inr 9,.inr 13,.inr 10,.inr 14}
def triple : Finset Position := {.inr 9,.inr 13,.inr 10}

theorem supported (b : Bool) : ∀ j, test b j ≠ one ↔ j ∈ if b then patch else triple := by
  cases b <;> decide +kernel

theorem test_weight :
    Quantum.weight (test false) = 3 ∧ Quantum.weight (test true) = 4 := by
  have s (b) : (univ.filter fun j => test b j ≠ one) = if b then patch else triple := by
    ext j
    rw [mem_filter,and_iff_right (mem_univ _),supported]
  simp only [Quantum.weight,s]
  decide +kernel

theorem real_word : ∀ i, test true i ≠ Y := by decide +kernel

def changed (x : State) : State :=
  Sum.elim (x ∘ Sum.inl) (fun i =>
    if i = 9 ∨ i = 13 then !(x (.inr i)) else x (.inr i))

theorem changes (b : Bool) (x : State) : flipWord (test b) x = changed x := by
  funext j
  cases j with
  | inl j => rfl
  | inr j =>
    simp only [flipWord,test,changed,Sum.elim_inr]
    cases b <;> split_ifs <;> simp_all [action]

theorem keeps_sign (x : State) : Bonds.signed (changed x) = Bonds.signed x := rfl

theorem value (b : Bool) (x : State) :
    coeff (test b) x = if b then
      (sign (x (.inr 10)) : ℂ) * sign (x (.inr 14))
    else -Complex.I * sign (x (.inr 13)) * sign (x (.inr 10)) := by
  have sub : (if b then patch else triple) ⊆ (univ : Finset Position) := subset_univ _
  unfold coeff
  rw [← prod_subset sub]
  · cases b <;> simp [patch,triple,test,Quantum.phase,Inertia.entry,Quantum.action]
  · intro j _ out
    have h : test b j = one := by_contra (fun n => out ((supported b j).mp n))
    simp [h,Quantum.phase,Inertia.entry,Quantum.action]

/-- Right spins equal to the base bit except where a transition
constraint changes that bit. Left spins are fixed by P. -/
def witness (q base : Bool) : State :=
  let v (i : Site) :=
    if (if q then i = 13 ∨ i = 14 else i = 9) then !base else base
  Sum.elim (fun i => !(v (invP i))) v

def next (q : Bool) : Row := if q then Q else R
def path (q : Bool) := if q then walkQ else walkR
def index (q : Bool) := if q then posQ else posR
def accepts (p : Row) (x : State) := Fits (pack x).1 (pack x).2 p

theorem checks : ∀ q base,
    accepts P (witness q base) ∧ accepts (next q) (changed (witness q base)) ∧
    witness q base (.inr 0) = base := by
  unfold accepts Fits
  decide +kernel

theorem connected : ∀ q, (∀ i, path q (index q i) = i) ∧
    (∀ i : Fin 24, next q (path q i.castSucc) = P (path q i.succ)) ∧ path q 0 = 0 := by
  decide +kernel

theorem witness_coeff (b q base : Bool) :
    coeff (test b) (witness q base) =
      (if q then (1:ℂ) else -1) * (if b then -1 else Complex.I) := by
  rw [value]
  cases b <;> cases q <;> cases base <;> simp [witness,sign]

assert_kernel_only test_weight
assert_kernel_only checks
assert_kernel_only witness_coeff
end
end TetraStereo.Clar.Circle
