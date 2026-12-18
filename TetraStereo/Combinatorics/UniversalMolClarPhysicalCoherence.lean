import TetraStereo.Combinatorics.UniversalMolClarPhysicalFour

/-! # Quantization of every real symmetric coherence of a collision pair

A coincidence on the computational diagonal rules out a double
contribution on one side only. The real symmetric difference is
therefore either zero or one signed unit in singlet units.
-/
namespace TetraStereo.Clar.Physical
open Equiv Quantum Product Matching Bonds
open scoped Classical ComplexConjugate
noncomputable section

def coherence {H : Type*} (v w : H → ℂ) (x y : H) :=
  (conj (v x) * v y + conj (v y) * v x) - (conj (w x) * w y + conj (w y) * w x)

def Ternary (d z : ℂ) := z = 0 ∨ z = d ∨ z = -d

theorem bit_pair {a b c d : ℂ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) :
    if a*b = 1 ∧ c*d = 1 then a*d + b*c = 2 else a*d + b*c = 0 ∨ a*d + b*c = 1 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num

variable {I : Type*} {E : I → I → Prop} {P Q R S : Drawing E}

def bit (P : Drawing E) (x : Bits I) : ℂ :=
  if fits P.val (flipped x) then 1 else 0

theorem binary (P : Drawing E) (x : Bits I) : bit P x = 0 ∨ bit P x = 1 := by
  unfold bit
  split <;> simp

def visits (P Q : Drawing E) (x y : Bits I) :=
  bit P x * bit Q y + bit Q x * bit P y

variable [Fintype I]

theorem collision.bits (h : collision P Q R S) (x : Bits I) :
    bit P x * bit Q x = bit R x * bit S x := by
  have t := congrFun h (flipped x)
  rw [←Columns.corner,←Columns.corner,←Columns.factor P.val Q.val _ rfl,
    ←Columns.factor R.val S.val _ rfl,map_mul,map_mul,eval_dimer,eval_dimer,eval_dimer,eval_dimer] at t
  exact t

theorem collision.ternary (h : collision P Q R S) (x y : Bits I) :
    Ternary 1 (visits P Q x y - visits R S x y) := by
  have a := bit_pair (binary P x) (binary Q x) (binary P y) (binary Q y)
  have b := bit_pair (binary R x) (binary S x) (binary R y) (binary S y)
  rw [h.bits,h.bits] at a
  unfold Ternary visits
  by_cases k : bit R x * bit S x = 1 ∧ bit R y * bit S y = 1
  · rw [if_pos k] at a b
    simp [a,b]
  · rw [if_neg k] at a b
    rcases a with a|a <;> rcases b with b|b <;> simp [a,b]

theorem coherence_eq (P Q R S : Drawing E) (x y : Bits I) :
    coherence (state P Q R S) (state R S P Q) x y =
      (Bonds.bond P.val x * Bonds.bond Q.val y + Bonds.bond Q.val x * Bonds.bond P.val y) -
      (Bonds.bond R.val x * Bonds.bond S.val y + Bonds.bond S.val x * Bonds.bond R.val y) := by
  simp only [coherence,state,mix,map_mul,map_add,map_sub,map_inv₀,map_ofNat,
    Complex.conj_I,Star.bond_real]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem coherence_bits (P Q R S : Drawing E) (x y : Bits I) :
    coherence (state P Q R S) (state R S P Q) x y =
      ((2:ℂ)^Fintype.card I)⁻¹ * (signed x * signed y) * (visits P Q x y - visits R S x y) := by
  have m : Dimer.d ^ Fintype.card I * Dimer.d ^ Fintype.card I =
      ((2:ℂ)^Fintype.card I)⁻¹ := by rw [←mul_pow,Dimer.d_sq,inv_pow]
  rw [coherence_eq,←m]
  simp only [encoded,visits,bit]
  ring

theorem collision.coherence_value (h : collision P Q R S) (x y : Bits I) :
    Ternary ((2:ℂ)^Fintype.card I)⁻¹ (coherence (state P Q R S) (state R S P Q) x y) := by
  rw [coherence_bits]
  have p := mul_self_eq_one_iff.mp (Support.sign_cancel x)
  have q := mul_self_eq_one_iff.mp (Support.sign_cancel y)
  rcases h.ternary x y with u|u|u <;> rcases p with p|p <;> rcases q with q|q <;>
    simp [Ternary,p,q,u]

assert_kernel_only coherence_eq
assert_kernel_only coherence_bits
assert_kernel_only collision.coherence_value
end
end TetraStereo.Clar.Physical
