import TetraStereo.Combinatorics.UniversalMolClarPhysicalOrder

/-! # Exact expansion of a marginal in its compatible Pauli moments -/
namespace TetraStereo.Clar.Physical
open Finset Quantum Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [DecidableEq I]

def masked (T : Finset (Sites I)) (a : Bits I) : Quantum.Word (Sites I) :=
  fun k => if k ∈ T then if a k then X else Z else Letter.one

def phaseAt (S : Finset (Sites I)) (z : Bits I) (k : Sites I) : ℂ :=
  if k ∈ S then Inertia.sign (z k) else 0

def signs (S : Finset (Sites I)) (z : Bits I) (T : Finset (Sites I)) :=
  ∏ k ∈ T, phaseAt S z k

theorem masked_real (T : Finset (Sites I)) (a : Bits I) (k) : masked T a k ≠ Y := by
  unfold masked
  split_ifs <;> decide

theorem signs_norm (S : Finset (Sites I)) (z : Bits I) : ‖signs S z S‖ = 1 := by
  rw [signs,norm_prod]
  refine prod_eq_one fun k u => ?_
  simp [phaseAt,u,Inertia.sign]
  split <;> norm_num

theorem signs_zero {S T : Finset (Sites I)} (z : Bits I) (h : ¬T ⊆ S) : signs S z T = 0 := by
  obtain ⟨k,p,q⟩ := not_subset.mp h
  exact prod_eq_zero p (by simp [phaseAt,q])

theorem local_split (S : Finset (Sites I)) (a z : Bits I) (k) (x y : Bool) :
    (if k ∈ S then (2:ℂ) else 1) *
      (if k ∈ S then projector (bra (a k) (z k)) else eye) x y =
    phaseAt S z k * pauli (if a k then X else Z) x y + eye x y := by
  by_cases m : k ∈ S
  · rw [if_pos m,if_pos m,project,phaseAt,if_pos m,Quantum.scaled,Pi.add_apply,
      Pi.add_apply,Quantum.scaled]
    ring
  simp [phaseAt,m]

variable [Fintype I]

theorem masked_weight (T : Finset (Sites I)) (a : Bits I) : Quantum.weight (masked T a) = T.card := by
  have e : support (masked T a) = T := by
    ext k
    by_cases m : k ∈ T <;> cases p : a k <;> simp [support,masked,m,p]
  exact congrArg card e

theorem masked_entry (T : Finset (Sites I)) (a x y : Bits I) :
    matrix (masked T a) x y =
      (∏ k ∈ T, pauli (if a k then X else Z) (x k) (y k)) * ∏ k ∈ Tᶜ, eye (x k) (y k) := by
  rw [matrix,tens,←prod_mul_prod_compl T]
  congr 1
  · exact prod_congr rfl fun k h => by simp [masked,h]
  exact prod_congr rfl fun k h => by simp [masked,mem_compl.mp h,pauli_one]

theorem expansion (S : Finset (Sites I)) (a z : Bits I) :
    Quantum.scaled ((2:ℂ)^S.card) (marginal S a z) =
      ∑ T : Finset (Sites I), Quantum.scaled (signs S z T) (matrix (masked T a)) := by
  have c : (2:ℂ)^S.card = ∏ k, if k ∈ S then (2:ℂ) else 1 := by
    rw [prod_ite_mem_eq S (fun _ => (2:ℂ)),prod_const]
  funext x y
  rw [Quantum.scaled,c,marginal,tens,←prod_mul_distrib]
  simp only [local_split,Fintype.prod_add,prod_mul_distrib,sum_apply,Quantum.scaled,signs,
    masked_entry,mul_assoc]

theorem read_expansion {r} (A : Ens (Bits I) r) (S : Finset (Sites I)) (a z : Bits I) :
    (2:ℂ)^S.card * read A (marginal S a z) =
      ∑ T : Finset (Sites I), signs S z T * read A (matrix (masked T a)) := by
  have e := congrArg (read A) (expansion S a z)
  rw [read_many] at e
  simpa only [Quantum.read,pair_scaled] using e

assert_kernel_only masked_weight
assert_kernel_only expansion
assert_kernel_only read_expansion
end
end TetraStereo.Clar.Physical
