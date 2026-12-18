import TetraStereo.Combinatorics.UniversalMolClarLoopStarSignals

/-! # Three Pauli settings on a star

All three words flip the same two bits, at the endpoints of the
Q edge. The XX word provides the zero reference. XYZ adds the R
neighbor, and XXZZ adds both the R and the P neighbors.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Letter Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [DecidableEq I] {P Q R : Perm I} {i : I}

def xx (Q : Perm I) (i : I) : Quantum.Word (Sites I) :=
  Sum.elim (fun j => if j = Q i then X else one) (fun j => if j = i then X else one)

def test (P Q R : Perm I) (i : I) (b : Bool) : Quantum.Word (Sites I) :=
  Sum.elim (fun j =>
    if j = Q i then X else if j = R i then Z else if j = P i ∧ b then Z else one)
    (fun j => if j = i then (if b then X else Y) else one)

def triple (Q R : Perm I) (i : I) : Finset (Sites I) := {.inr i,.inl (Q i),.inl (R i)}
def patch (P Q R : Perm I) (i : I) : Finset (Sites I) := insert (.inl (P i)) (triple Q R i)

theorem real_word (P Q R : Perm I) (i : I) : ∀ j, test P Q R i true j ≠ Y := by
  rintro (j|j) <;> simp only [test,Sum.elim_inl,Sum.elim_inr,if_true] <;> split_ifs <;> decide

def toggle (Q : Perm I) (i : I) (x : Bits I) : Bits I :=
  Sum.elim (fun j => if j = Q i then !(x (.inl j)) else x (.inl j))
    (fun j => if j = i then !(x (.inr j)) else x (.inr j))

theorem xx_changes (Q : Perm I) (i : I) (x : Bits I) :
    flipWord (xx Q i) x = toggle Q i x := by
  funext j
  cases j <;> simp only [flipWord,xx,toggle,Sum.elim_inl,Sum.elim_inr] <;>
    split_ifs <;> rfl

theorem changes (P Q R : Perm I) (i : I) (b : Bool) (x : Bits I) :
    flipWord (test P Q R i b) x = toggle Q i x := by
  funext j
  cases j <;> simp only [flipWord,test,toggle,Sum.elim_inl,Sum.elim_inr] <;>
    split_ifs <;> rfl

theorem toggle_iff (Q : Perm I) (i : I) (x : Bits I) :
    accepts Q (toggle Q i x) ↔ accepts Q x := by
  unfold accepts fits
  refine forall_congr' fun j => ?_
  by_cases e : j = i
  · subst j
    simp [flipped,toggle]
  · simp [flipped,toggle,e,Q.injective.ne e]

theorem Fork.toggled_right (f : Fork P Q R i) {x : Bits I}
    (h : accepts R (toggle Q i x)) : x (.inl (R i)) = x (.inr i) := by
  simpa [toggle,f.distinct.symm] using h.at_site i

variable [Fintype I]

theorem supported (P Q R : Perm I) (i : I) (b : Bool) :
    support (test P Q R i b) = if b then patch P Q R i else triple Q R i := by
  ext j
  cases j <;> cases b <;> simp [support,test,patch,triple] <;>
    split_ifs <;> simp_all

omit [Fintype I] in
theorem Fork.sizes (f : Fork P Q R i) :
    (triple Q R i).card = 3 ∧ (patch P Q R i).card = 4 := by
  simp [triple,patch,f.left,f.right,f.distinct]

theorem Fork.weights (f : Fork P Q R i) :
    Quantum.weight (test P Q R i false) = 3 ∧ Quantum.weight (test P Q R i true) = 4 := by
  change (support _).card = _ ∧ (support _).card = _
  rw [supported,supported]
  exact f.sizes

theorem xx_size (Q : Perm I) (i : I) : Quantum.weight (xx Q i) = 2 := by
  have e : support (xx Q i) = {.inr i,.inl (Q i)} := by
    ext j
    cases j <;> simp [support,xx]
  change (support _).card = _
  rw [e]
  simp

theorem xx_value (Q : Perm I) (i : I) (x : Bits I) : coeff (xx Q i) x = 1 := by
  apply prod_eq_one
  rintro (j|j) _
  all_goals
    simp only [xx,Sum.elim_inl,Sum.elim_inr]
    split_ifs <;> simp [Quantum.phase,Inertia.entry,Quantum.action]

theorem Fork.value (f : Fork P Q R i) (b : Bool) (x : Bits I) :
    coeff (test P Q R i b) x =
      if b then (sign (x (.inl (P i))) : ℂ) * sign (x (.inl (R i)))
      else -Complex.I * sign (x (.inr i)) * sign (x (.inl (R i))) := by
  unfold coeff
  rw [← prod_subset (subset_univ (support (test P Q R i b))),supported]
  · cases b <;> simp [triple,patch,test,Quantum.phase,Inertia.entry,Quantum.action,
      f.left,f.right,f.distinct,f.distinct.symm]
  · intro j hu out
    have e : test P Q R i b j = one := by_contra (fun n => out (mem_filter.mpr ⟨hu,n⟩))
    simp [e,Quantum.phase,Inertia.entry,Quantum.action]

theorem sign_toggle (Q : Perm I) (i : I) (x : Bits I) :
    signed (toggle Q i x) = -signed x := by
  have e : (∏ j ∈ univ.erase (Q i), if toggle Q i x (.inl j) then (-1:ℂ) else 1) =
      ∏ j ∈ univ.erase (Q i), if x (.inl j) then (-1:ℂ) else 1 := by
    refine prod_congr rfl fun j hj => ?_
    simp [toggle,(mem_erase.mp hj).1]
  rw [signed,signed,← mul_prod_erase _ _ (mem_univ (Q i)),e,
    ← mul_prod_erase univ (fun j => if x (.inl j) then (-1:ℂ) else 1) (mem_univ (Q i))]
  cases h : x (.inl (Q i)) <;> simp [toggle,h]

assert_kernel_only Fork.weights
assert_kernel_only Fork.value
assert_kernel_only sign_toggle
end
end TetraStereo.Clar.Star
