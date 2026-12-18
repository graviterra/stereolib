import TetraStereo.Combinatorics.UniversalMolClarPhysicalEdge
import TetraStereo.Combinatorics.UniversalMolClarNullity
import TetraStereo.Combinatorics.UniversalMolClarLoopStarBase

/-! # Unit physical rays from any coincident pair of double drawings

The sum/difference witness needs no unknown scalar. Its probability
at each computational word is one fourth of the four individual
probabilities, including all singlet signs and normalization factors.
-/
namespace TetraStereo.Clar.Physical
open Finset Equiv Quantum Product Matching MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section

def mix (a b c d : ℂ) : ℂ := (2:ℂ)⁻¹ * (a+b+Complex.I*(c-d))

theorem mix_square {a b c d : ℂ} (ha : conj a = a) (hb : conj b = b)
    (hc : conj c = c) (hd : conj d = d) (h : a*b = c*d) :
    conj (mix a b c d) * mix a b c d =
      (conj a*a+conj b*b+conj c*c+conj d*d)/4 := by
  simp only [mix,map_mul,map_add,map_sub,map_inv₀,map_ofNat,Complex.conj_I,ha,hb,hc,hd]
  linear_combination h/2 - (c-d)^2/4 * Complex.I_sq

variable {I : Type*} [Fintype I] {E : I → I → Prop}

def state (P Q R S : Drawing E) (z : Bits I) :=
  mix (Bonds.bond P.val z) (Bonds.bond Q.val z) (Bonds.bond R.val z) (Bonds.bond S.val z)

def formal (P Q R S : Drawing E) : Poly (Sites I) :=
  C (Dimer.d^Fintype.card I) * (C (2:ℂ)⁻¹ *
    (dimer P.val+dimer Q.val+C Complex.I*(dimer R.val-dimer S.val)))

theorem formal_in (P Q R S : Drawing E) : BondSpace E (formal P Q R S) := by
  have m (T : Drawing E) : BondSpace E (dimer T.val) := .atom ⟨_,T.property,rfl⟩
  rw [formal,sub_eq_add_neg,←neg_one_mul (dimer S.val),←map_one C,←map_neg]
  exact .scale _ (.scale _ (.add (.add (m _) (m _)) (.scale _ (.add (m _) (.scale _ (m _))))))

theorem convert_state (P Q R S : Drawing E) :
    Support.convert (state P Q R S) = outcomes (formal P Q R S) := by
  funext z
  simp only [Support.convert_apply,state,mix,Bonds.encoded,Support.sign_flip,Support.flipped_twice,
    outcomes,formal,map_mul,map_add,map_sub,eval_C,eval_dimer]
  have h := congrArg (fun a => a * (Dimer.d^Fintype.card I * mix (if fits P.val z then 1 else 0)
      (if fits Q.val z then 1 else 0) (if fits R.val z then 1 else 0)
      (if fits S.val z then 1 else 0))) (Support.sign_cancel z)
  simp only [mix] at h
  linear_combination h

variable {P Q R S : Drawing E}

def collision (P Q R S : Drawing E) :=
  Columns.entry (duo P Q) = Columns.entry (duo R S)

theorem collision.product (h : collision P Q R S) (z : Bits I) :
    Bonds.bond P.val z * Bonds.bond Q.val z = Bonds.bond R.val z * Bonds.bond S.val z := by
  have t := congrFun h (Bonds.flipped z)
  rw [←Columns.corner,←Columns.corner,←Columns.factor P.val Q.val _ rfl,
    ←Columns.factor R.val S.val _ rfl,map_mul,map_mul,eval_dimer,eval_dimer,eval_dimer,eval_dimer] at t
  simp only [Bonds.encoded]
  linear_combination (Dimer.d^Fintype.card I * Bonds.signed z)^2 * t

theorem collision.square (h : collision P Q R S) (z : Bits I) :
    conj (state P Q R S z) * state P Q R S z =
      (conj (Bonds.bond P.val z) * Bonds.bond P.val z +
       conj (Bonds.bond Q.val z) * Bonds.bond Q.val z +
       conj (Bonds.bond R.val z) * Bonds.bond R.val z +
       conj (Bonds.bond S.val z) * Bonds.bond S.val z)/4 :=
  mix_square (Star.bond_real _ _) (Star.bond_real _ _) (Star.bond_real _ _) (Star.bond_real _ _)
    (h.product z)

theorem collision.same (h : collision P Q R S) :
    SameZ (vector (state P Q R S)) (vector (state R S P Q)) := by
  apply Support.labelled_z.mpr
  intro z
  apply Complex.ofReal_injective
  have g : collision R S P Q := Eq.symm h
  rw [Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self,h.square,g.square]
  ring

variable [DecidableEq I]

theorem drawn_state (P Q R S : Drawing E) : Support.Drawn E (vector (state P Q R S)) := by
  rw [Support.drawn_iff,Support.inSpan_vector,Support.stored_iff,convert_state]
  exact (outcomes_iff _ (Columns.thin (formal_in P Q R S))).mpr (formal_in P Q R S)

theorem collision.unit (h : collision P Q R S) :
    read (vector (state P Q R S)) eye = 1 := by
  have m (T : Drawing E) := Bonds.bond_norm T.val
  simp only [form_eye] at m
  rw [read_vector,form_eye]
  simp only [h.square,←sum_div,sum_add_distrib,m]
  norm_num

assert_kernel_only convert_state
assert_kernel_only drawn_state
assert_kernel_only collision.same
assert_kernel_only collision.unit
end
end TetraStereo.Clar.Physical
