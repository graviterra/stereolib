import TetraStereo.Combinatorics.UniversalMolClarPhysicalMix

/-! # The exact opposite-sublattice response of the four-state witness -/
namespace TetraStereo.Clar.Physical
open Finset Equiv Quantum Product Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop}

theorem mix_mul (t a b c d : ℂ) :
    t * mix a b c d = mix (t*a) (t*b) (t*c) (t*d) := by
  unfold mix
  ring

theorem dot_state (W : Row (Sites I)) (P Q R S : Drawing E) :
    Product.dot W (state P Q R S) =
      mix (Product.dot W (Bonds.bond P.val)) (Product.dot W (Bonds.bond Q.val))
        (Product.dot W (Bonds.bond R.val)) (Product.dot W (Bonds.bond S.val)) := by
  simp only [Product.dot,state,mix_mul]
  simp only [mix,←mul_sum,sum_add_distrib,sum_sub_distrib]

theorem vector_raw (v : Bits I → ℂ) (W : Row (Sites I)) :
    read (vector v) (effect W) = conj (Product.dot W v) * Product.dot W v := by
  rw [read_vector,form_effect]

variable [DecidableEq I]

theorem vector_effect (v : Bits I → ℂ) (W : Row (Sites I)) :
    read (vector v) (effect W) = conj (Product.dot W v) * Product.dot W v := by
  exact Eq.trans (read_inst _ _) (vector_raw v W)

def probability (P Q R S : Drawing E) (i j : I) (x y : Bool) : ℂ :=
  read (vector (state P Q R S)) (edgeTest i j x y)

def strength (a b c d : ℂ) := conj (mix a b c d) * mix a b c d

theorem response (P Q R S : Drawing E) (i j : I) (x y : Bool) :
    probability P Q R S i j x y =
      ((2:ℂ)^Fintype.card I)⁻¹ *
        strength (edgeValue i j x y P.val) (edgeValue i j x y Q.val)
          (edgeValue i j x y R.val) (edgeValue i j x y S.val) := by
  rw [probability,edge_effect,vector_effect,dot_state]
  simp only [lab_bond,edge_amplitude]
  rw [←mix_mul,map_mul,map_pow,Dimer.d_real,mul_mul_mul_comm,←mul_pow,Dimer.d_sq,inv_pow]
  rfl

theorem strength_eq {a b c d : ℂ} (ha : conj a = a) (hb : conj b = b)
    (hc : conj c = c) (hd : conj d = d) :
    strength a b c d = ((a+b)^2 + (c-d)^2)/4 := by
  simp only [strength,mix,map_mul,map_add,map_sub,map_inv₀,map_ofNat,Complex.conj_I,ha,hb,hc,hd]
  linear_combination -(c-d)^2/4 * Complex.I_sq

omit [Fintype I] in
theorem real_value (i j : I) (x y : Bool) (P : Perm I) :
    conj (edgeValue i j x y P) = edgeValue i j x y P := by
  unfold edgeValue
  split_ifs <;> simp [map_ofNat]

theorem difference (P Q R S : Drawing E) (i j : I) (x y : Bool) :
    probability P Q R S i j x y - probability R S P Q i j x y =
      ((2:ℂ)^Fintype.card I)⁻¹ *
        (edgeValue i j x y P.val * edgeValue i j x y Q.val -
         edgeValue i j x y R.val * edgeValue i j x y S.val) := by
  rw [response,response,strength_eq (real_value ..) (real_value ..) (real_value ..) (real_value ..),
    strength_eq (real_value ..) (real_value ..) (real_value ..) (real_value ..)]
  ring

assert_kernel_only response
assert_kernel_only difference
end
end TetraStereo.Clar.Physical
