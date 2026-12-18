import TetraStereo.Combinatorics.UniversalMolClarPhysicalScaling
import TetraStereo.Combinatorics.UniversalMolClarSixQuad

/-! # A physical obstruction through three-spin reduced density matrices

Replacing each pure standard by its conjugation average preserves
all X/Z data. The resulting real two-column mixtures agree even on
all three-spin marginals with arbitrary complex measurement axes.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Inertia Letter Matching Product
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {P Q R S : Drawing E}

omit [Fintype I] [DecidableEq I] in
def quad (P Q R S : Drawing E) : Six.Quad I := ⟨P.val,Q.val,R.val,S.val⟩

omit [Fintype I] [DecidableEq I] in
theorem legal (P Q R S : Drawing E) : (quad P Q R S).Legal E :=
  ⟨P.property,Q.property,R.property,S.property⟩

theorem products {r s} {A : Ens (Bits I) r} {B : Ens (Bits I) s} :
    Six.Products A B ↔ Tables A B := symmetric_iff.symm

theorem portrait_eq (r) (A : Ens (Bits I) r) : Six.portrait A = portrait A := by
  rw [Six.portrait,portrait]
  congr 1
  funext j
  rw [Six.amplitude,Six.stored_ket]
  rfl

omit [DecidableEq I] in
theorem linked_gram (P Q R S : Drawing E) (x y : Bits I) :
    2 * gram (quad P Q R S).linked x y =
      conj (state P Q R S x) * state P Q R S y + conj (state P Q R S y) * state P Q R S x := by
  let D := quad P Q R S
  rw [gram,Fin.sum_univ_two,D.real,D.real]
  simp only [D,quad,Six.Quad.linked,Matrix.cons_val_zero,Matrix.cons_val_one,
    state,mix,map_mul,map_add,map_sub,map_inv₀,map_ofNat,Complex.conj_I,Star.bond_real]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem linked_read (P Q R S : Drawing E) (M : Obs (Bits I)) (s : ∀ x y, M x y = M y x) :
    read (quad P Q R S).linked M = read (ray P Q R S) M := by
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [ray,read_vector,Quantum.read,Quantum.pair]
  simp only [mul_sum,←mul_assoc,linked_gram]
  exact sym_sum (fun x y => conj (state P Q R S x) * state P Q R S y) M s

theorem linked_tables (P Q R S : Drawing E) : Tables (quad P Q R S).linked (ray P Q R S) := by
  intro a o
  apply linked_read
  intro x y
  simp only [effect,map_prod,setting_real a o _ _,mul_comm]

theorem collision.obstruction (f : collision P Q R S) (n : duo P Q ≠ duo R S) :
    ∃ A B : Ens (Bits I) 2, Six.RealColumns A ∧ Six.RealColumns B ∧
      Support.Drawn E A ∧ read A eye = 1 ∧ Support.Drawn E B ∧ read B eye = 1 ∧
      SameZ A B ∧ UpTo 3 A B ∧ ¬Tables A B := by
  let D := quad P Q R S
  have o : D.Overlap := f.product
  have h : D.Legal E := legal ..
  refine ⟨D.linked,D.swap.linked,D.real,D.swap.real,h.drawn,o.unit,h.swap.drawn,o.swap.unit,
    o.same,Six.Quad.agree_three h o,?_⟩
  intro k
  apply f.not_tables n
  intro a z
  exact (linked_tables P Q R S a z).symm.trans ((k a z).trans (linked_tables R S P Q a z))

assert_kernel_only products
assert_kernel_only portrait_eq
assert_kernel_only linked_tables
assert_kernel_only collision.obstruction
end
end TetraStereo.Clar.Physical
