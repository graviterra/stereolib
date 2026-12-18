import TetraStereo.Combinatorics.UniversalMolClarSixFrameAdjust

/-! # Parameter count in a normalized polynomial plane
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {P Q : ℂ[X]} {n i j : ℕ} {z : ℂ}

def unused (n i j : ℕ) := ((Finset.range (n+1)).erase i).erase j

def slots (n i j : ℕ) (P Q : ℂ[X]) :=
  (unused n i j).image P.coeff ∪ (unused n i j).image Q.coeff

theorem Pins.slots_bound (h : Pins P Q i j) (ai : i ≤ n) (aj : j ≤ n) :
    (slots n i j P Q).card ≤ 2*n-2 := by
  have e : (unused n i j).card = n-1 := by
    rw [unused,card_erase_of_mem (mem_erase.mpr ⟨h.ne.symm,mem_range.mpr (by omega)⟩),
      card_erase_of_mem (mem_range.mpr (by omega)),card_range]
    omega
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))

theorem Pins.coefficients (h : Pins P Q i j) (p : P.natDegree ≤ n) (q : Q.natDegree ≤ n)
    {S : Finset ℂ} (m : slots n i j P Q ⊆ S) (l : ℕ) :
    P.coeff l ∈ rational S ∧ Q.coeff l ∈ rational S := by
  by_cases d : n < l
  · rw [coeff_eq_zero_of_natDegree_lt (p.trans_lt d),coeff_eq_zero_of_natDegree_lt (q.trans_lt d)]
    exact ⟨(rational S).zero_mem,(rational S).zero_mem⟩
  by_cases u : l = i
  · rw [u,h.left,h.lower]
    exact ⟨(rational S).one_mem,(rational S).zero_mem⟩
  by_cases v : l = j
  · rw [v,h.upper,h.right]
    exact ⟨(rational S).zero_mem,(rational S).one_mem⟩
  have g : l ∈ unused n i j := by simp [unused,v,u];omega
  exact ⟨algebra_gen (m (mem_union_left _ (mem_image_of_mem _ g))),
    algebra_gen (m (mem_union_right _ (mem_image_of_mem _ g)))⟩

theorem Free.dependence (f : Free P Q) (c : secant P Q z (conj z) = 0) :
    ∃ v : ℂ, ∀ S : Finset ℂ, v ∈ S →
      (∀ i, P.coeff i ∈ rational S ∧ Q.coeff i ∈ rational S) →
      Over S z ∧ Over S (conj z) := by
  by_cases a : P.eval z = 0 ∧ Q.eval z = 0
  · exact ⟨conj z,fun _ h e =>
      ⟨algebra_root (fun i => (e i).1) f.nonzero.1 a.1,over_mem h⟩⟩
  refine ⟨z,fun S m e => ⟨over_mem m,?_⟩⟩
  let T := C (P.eval z) * Q - C (Q.eval z) * P
  have u : T ≠ 0 :=
    fun t => a (And.symm (f.relation (sub_eq_zero.mp t).symm))
  refine algebra_root (fun i => ?_) u (by unfold T; rw [eval_sub,eval_mul,eval_mul,eval_C,eval_C];exact c)
  unfold T; rw [coeff_sub,coeff_C_mul,coeff_C_mul]
  exact (rational S).sub_mem ((rational S).mul_mem
    (coefficients_eval (fun j => (e j).1) (algebra_gen m)) (e i).2)
    ((rational S).mul_mem (coefficients_eval (fun j => (e j).2) (algebra_gen m)) (e i).1)

assert_kernel_only Pins.slots_bound
assert_kernel_only Free.dependence
end
end TetraStereo.Clar.Six.Frame
