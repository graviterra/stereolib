import TetraStereo.Combinatorics.UniversalMolClarTorCostToggle

/-! # Cancellation from two broken P bonds

A configuration with two broken P bonds cannot be repaired to P
by any one spin flip. If a common dimer is also broken, the
collective equation reduces to the two endpoint flips of that
dimer. The corresponding amplitudes are therefore opposite.
-/
namespace TetraStereo.Clar.TorCost.Locality
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Circle (pStar qStar rStar)
variable {h i n : ℕ}
open Support (flipAt flipEquiv flip_here flip_away flip_twice)
variable {j : Fin h} {a b : J} {x : Torus.State h}

def Balance (A : Ens (Torus.State h) i) :=
  ∀ k, Support.collective univ (Quantum.ket A k) = 0

def Two (j : Fin h) (x : Torus.State h) :=
  ∃ a b : J, a ≠ b ∧ ¬bondOK j pStar a x ∧ ¬bondOK j pStar b x

theorem cannot_repair (p : Two j x) (c : Loc h) : ¬obeys j pStar (flipAt c x) := by
  obtain ⟨a,b,d,u,v⟩ := p
  intro e
  have broken (k) (n : ¬bondOK j pStar k x) :
      c = left j (pStar k) ∨ c = right j k := by
    by_contra! t
    have z := e k
    rw [bondOK,flip_away t.1.symm,flip_away t.2.symm] at z
    exact n z
  have ne := pStar.injective.ne d
  have t := broken a u
  have m := broken b v
  rcases t with rfl|rfl <;> simp [left,right,d,ne] at m

variable {A : Ens (Torus.State h) i}

theorem cancellation (w : Balance A) (g : Broad j (law A)) (c : common a)
    (d : Two j x) (k : ¬bondOK j qStar a x) (b : Fin i) :
    A (flipAt (right j a) x) b + A (flipAt (left j (qStar a)) x) b = 0 := by
  let S : Finset (Loc h) := {right j a,left j (qStar a)}
  have e : (∑ z ∈ S, A (flipAt z x) b) = ∑ z, A (flipAt z x) b := by
    apply sum_subset (subset_univ _)
    intro z _ n
    apply (law_eq_zero A _).mp
    by_contra m
    have t := ((g _ m).resolve_left (cannot_repair d z)) a c
    simp only [S,mem_insert,mem_singleton,not_or] at n
    rw [bondOK,flip_away (Ne.symm n.2),flip_away (Ne.symm n.1)] at t
    exact k t
  have r : ∑ z, A (flipAt z x) b = 0 := congrFun (w b) x
  simpa [S,right,left] using e.trans r

theorem toggle_from_right (w : Balance A) (g : Broad j (law A)) (c : common a)
    (u : fixed j x) (d : Two j (flipAt (right j a) x)) :
    law A (toggle j a x) = law A x := by
  have v : ¬bondOK j qStar a (flipAt (right j a) x) := by
    have t := u a c
    rw [bondOK] at t
    rw [bondOK,flip_away (by simp [left,right]),flip_here,t,Bool.not_not]
    cases x (right j a) <;> decide
  apply sum_congr rfl
  intro b _
  have t := cancellation w g c d v b
  rw [flip_twice,← toggle_def] at t
  rw [eq_neg_of_add_eq_zero_right t,Complex.normSq_neg]

theorem toggle_from_left (w : Balance A) (g : Broad j (law A)) (c : common a)
    (u : fixed j x) (d : Two j (flipAt (left j (qStar a)) x)) :
    law A (toggle j a x) = law A x := by
  have v : ¬bondOK j qStar a (flipAt (left j (qStar a)) x) := by
    have t := u a c
    rw [bondOK] at t
    rw [bondOK,flip_here,flip_away (by simp [left,right]),t,Bool.not_not]
    cases x (right j a) <;> decide
  apply sum_congr rfl
  intro b _
  have t := cancellation w g c d v b
  rw [flip_twice,commute,← toggle_def] at t
  rw [eq_neg_of_add_eq_zero_left t,Complex.normSq_neg]

assert_kernel_only cancellation
assert_kernel_only toggle_from_left
assert_kernel_only toggle_from_right
end
end TetraStereo.Clar.TorCost.Locality
