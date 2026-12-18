import TetraStereo.Combinatorics.UniversalMolClarSixPureDisjoint
import TetraStereo.Combinatorics.UniversalMolClarSixBoundary

/-! # Passing from two real columns to one complex ket

The two-column density becomes the real part of a rank-one
density. This preserves all real-product measurements and all
reductions of the real part.
-/
namespace TetraStereo.Clar.Six
open Finset Quantum Inertia Quantum.Ranks Support
open scoped Classical ComplexConjugate
noncomputable section

variable {H I : Type*}

def complexify (A : Ens H 2) := vector (ket A 0 + Complex.I • ket A 1)

theorem complexify_real {A : Ens H 2} (h : RealColumns A) : gram (realPart (complexify A)) = gram A := by
  funext x y
  rw [realPart_pair,gram_bar]
  unfold RealColumns at h
  simp only [gram,complexify,vector,Quantum.ket,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Fintype.sum_unique,Fin.sum_univ_two,map_add,map_mul,Complex.conj_I,h,map_neg]
  ring_nf
  norm_num

theorem complexify_z {A : Ens H 2} (h : RealColumns A) : SameZ (complexify A) A := by
  intro x
  have e := congrFun (congrFun (complexify_real h) x) x
  rw [realPart_gram,row_mass,row_mass,Complex.ofReal_re] at e
  rw [row_mass,row_mass]
  exact e

variable [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {A B : Ens (Bits I) 2}

theorem complexify_drawn (t : Drawn E A) : Drawn E (complexify A) := by
  rw [drawn_iff,complexify,inSpan_vector]
  exact Submodule.add_mem _ (drawn_iff.mp t 0) (Submodule.smul_mem _ _ (drawn_iff.mp t 1))

theorem complexify_read (h : RealColumns A) {w : Quantum.Word (Sites I)} (p : RealWord w) :
    read (complexify A) (matrix w) = read A (matrix w) := by
  rw [←real_part_test _ p,Quantum.read,complexify_real h]
  rfl

theorem complexify_products (h : RealColumns A) (k : RealColumns B) :
    Products (complexify A) (complexify B) ↔ Products A B := by
  rw [products_iff,products_iff]
  exact forall_congr' fun _ => forall_congr' fun f => by rw [complexify_read h f,complexify_read k f]

theorem complexify_low (h : RealColumns A) (k : RealColumns B) (t : ℕ) :
    UpTo t (realPart (complexify A)) (realPart (complexify B)) ↔ UpTo t A B := by
  rw [up_to_iff,up_to_iff]
  simp only [Quantum.read,complexify_real h,complexify_real k]

assert_kernel_only complexify_real
assert_kernel_only complexify_z
assert_kernel_only complexify_products
assert_kernel_only complexify_low
end
end TetraStereo.Clar.Six
