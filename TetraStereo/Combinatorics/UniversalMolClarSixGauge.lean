import TetraStereo.Combinatorics.UniversalMolClarSupportConfinement
import TetraStereo.Combinatorics.UniversalMolClarLoopMarginals

/-! # The physical singlet gauge as a product of Pauli matrices

Left sites carry a Z sign, right sites are complemented. This
changes the sign of some moments and preserves the letters.
-/
namespace TetraStereo.Clar.Six
open Finset Inertia Letter Quantum Bonds
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} {E : I → I → Prop} {r s : ℕ}

def gauge : Quantum.Word (Sites I) := Sum.elim (fun _ => Z) (fun _ => X)

theorem turn (x : Bits I) : flipWord gauge x = flipped x := by
  funext j
  cases j <;> rfl

theorem gauge_ne (j : Sites I) : gauge j ≠ one := by cases j <;> simp [gauge]

theorem pull_pauli (a b : Letter) (ha : a ≠ one) :
    pull (pauli a) (pauli b) = scaled (factor a b) (pauli b) := by
  funext x y
  cases a <;> try contradiction
  all_goals cases b <;> cases x <;> cases y <;>
    norm_num [pull,form,scaled,pauli,factor,entry,sign,Complex.I_mul_I] <;>
    simp [reduceCtorEq]

variable [Fintype I]

theorem gauge_coeff (x : Bits I) : coeff gauge x = signed x := by
  have xq (b : Bool) : Quantum.phase X b = 1 := by cases b <;> rfl
  have zq (b : Bool) : Quantum.phase Z b = if b then (-1:ℂ) else 1 := by
    cases b <;> simp [Quantum.phase,action,entry,sign]
  simp [coeff,Fintype.prod_sum_type,gauge,xq,zq,signed]

def gaugeSign (w : Quantum.Word (Sites I)) := ∏ i, factor (gauge i) (w i)

theorem gaugeSign_ne (w : Quantum.Word (Sites I)) : gaugeSign w ≠ 0 := by
  refine prod_ne_zero_iff.mpr (fun i _ => ?_)
  unfold factor
  split <;> simp

variable [DecidableEq I]
theorem gauge_pull (w : Quantum.Word (Sites I)) :
    pull (matrix gauge) (matrix w) = scaled (gaugeSign w) (matrix w) := by
  rw [matrix,matrix,pull_tens]
  simp only [Function.comp_apply,pull_pauli _ _ (gauge_ne _)]
  exact tens_scaled (fun j => pauli (w j)) (fun j => factor (gauge j) (w j))

variable {A : Ens (Bits I) r} {B : Ens (Bits I) s}

def stored (A : Ens (Bits I) r) := encode (matrix gauge) A

theorem stored_ket (A : Ens (Bits I) r) (j : Fin r) :
    Quantum.ket (stored A) j = Support.convert (Quantum.ket A j) := by
  funext x
  have e (y : Bits I) : x = flipped y ↔ y = flipped x := by
    constructor <;> rintro rfl <;> simp
  simp [stored,encode,Quantum.ket,lift,monomial_pauli,turn,gauge_coeff,e,Support.convert_apply,
    mul_comm]

theorem stored_read (A : Ens (Bits I) r) (w : Quantum.Word (Sites I)) :
    read (stored A) (matrix w) = gaugeSign w * read A (matrix w) := by
  rw [stored,compress,gauge_pull,Quantum.read,pair_scaled,Quantum.read]

theorem real_moments :
    (∀ w, RealWord w → table (stored A) w = table (stored B) w) ↔
    (∀ w, RealWord w → read A (matrix w) = read B (matrix w)) := by
  simp only [←Complex.ofReal_inj,moments,stored_read,mul_right_inj' (gaugeSign_ne _)]

theorem rotation_synthesis (a : Matching.Coeff E) {U : Obs Bool} (d : det U = 1) :
    lift (power (Sites I) U) (Support.synthesize a) = Support.synthesize a := by
  funext y
  simp only [Support.synthesize,lift,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro P _
  rw [←mul_sum]
  exact congrArg (a P * ·) (congrFun (rotation P.val d) y)

theorem invariant_of_drawn (h : Support.Drawn E A) : Quantum.Invariant A := by
  obtain ⟨a,eq⟩ := h
  intro U d
  funext y j
  change lift _ (Quantum.ket A j) y = Quantum.ket A j y
  rw [←eq,rotation_synthesis _ d]

assert_kernel_only gauge_pull
assert_kernel_only real_moments
assert_kernel_only invariant_of_drawn
end
end TetraStereo.Clar.Six
