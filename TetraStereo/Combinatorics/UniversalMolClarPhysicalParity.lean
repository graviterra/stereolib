import TetraStereo.Combinatorics.UniversalMolClarPhysicalPulse

/-! # Pauli moments as signs of a normalized setting

Every Pauli word made of measured axes and identities is an
observable of the same setting. Its probability contrast is
bounded by twice the total variation of that setting.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Inertia Letter Product
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} {a : Bits I} {w : Quantum.Word (Sites I)}

def Observed (w : Quantum.Word (Sites I)) (a : Bits I) :=
  ∀ k, w k = Letter.one ∨ w k = if a k then X else Z

def labelSign (l : Letter) (b : Bool) : ℝ :=
  if l = Letter.one then 1 else Inertia.sign b

theorem local_observed {l : Letter} {a : Bool}
    (p : l = Letter.one ∨ l = if a then X else Z) (x y : Bool) :
    pauli l x y = ∑ b : Bool, (labelSign l b : ℂ) * projector (bra a b) x y := by
  rcases p with rfl|rfl <;> cases a <;> cases x <;> cases y <;>
    norm_num [pauli,Inertia.entry,labelSign,Inertia.sign,projector,bra,Dimer.d_sq,
      show X ≠ Letter.one by decide,show Z ≠ Letter.one by decide]

theorem observed {w : Quantum.Word (Sites I)} (g : ∀ k, w k ≠ Y) :
    Observed w (fun k => decide (w k = X)) := by
  intro k
  have t := g k
  cases p : w k <;> simp_all

theorem pulse_observed [DecidableEq I] (i j u v : Sites I) :
    Observed (pulse i j u v) (xmask i j) := by
  intro k
  simp only [pulse,xmask,decide_eq_true_eq]
  split_ifs <;> simp

variable [Fintype I]

def parity (w : Quantum.Word (Sites I)) (x : Bits I) : ℝ :=
  ∏ k, labelSign (w k) (x k)

theorem parity_abs (w : Quantum.Word (Sites I)) (x : Bits I) : |parity w x| = 1 := by
  rw [parity,Finset.abs_prod]
  exact prod_eq_one fun _ _ => by unfold labelSign Inertia.sign;split_ifs <;> simp

theorem Observed.parity_sum [DecidableEq I] (p : Observed w a) :
    matrix w = ∑ x, Quantum.scaled (parity w x) (effect (setting a x)) := by
  funext y z
  have e (k : Sites I) : pauli (w k) (y k) (z k) =
      ∑ b : Bool, (labelSign (w k) b : ℂ) * projector (bra (a k) b) (y k) (z k) :=
    local_observed (p k) _ _
  simp only [matrix,tens,Function.comp_apply,e,Fintype.prod_sum,prod_mul_distrib,sum_apply,parity,
    Complex.ofReal_prod,Quantum.scaled,effect_tens,setting]

variable [DecidableEq I] {r s : ℕ}

theorem Observed.parity_read (p : Observed w a) (A : Ens (Bits I) r) :
    read A (matrix w) = ∑ x, (parity w x : ℂ) * read A (effect (setting a x)) := by
  rw [p.parity_sum,read_many]
  simp only [Quantum.read,pair_scaled]

theorem Observed.variation (p : Observed w a) (A : Ens (Bits I) r) (B : Ens (Bits I) s) :
    ‖contrast A B (matrix w)‖ ≤ 2 * variation A B a := by
  rw [contrast,p.parity_read,p.parity_read,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Physical.variation,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact le_of_eq (sum_congr rfl fun x _ => by
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,parity_abs,one_mul];rfl)

theorem refines_pauli (g : ∀ k, w k ≠ Y) : Refines (matrix w) := by
  let a := fun k => decide (w k = X)
  refine ⟨∑ x, parity w x • (storedEvent a x).probability,fun _ A => ?_⟩
  rw [(observed g).parity_read]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_sum,
    Complex.ofReal_mul,joint]
  rfl

assert_kernel_only pulse_observed
assert_kernel_only Observed.parity_read
assert_kernel_only Observed.variation
assert_kernel_only refines_pauli
end
end TetraStereo.Clar.Physical
