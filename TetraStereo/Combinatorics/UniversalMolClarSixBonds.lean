import TetraStereo.Combinatorics.UniversalMolClarSixImage
import TetraStereo.Combinatorics.UniversalMolClarLoopStarBase

/-! # Overlaps and local tests of singlet products -/
namespace TetraStereo.Clar.Six
open Finset Equiv Quantum Inertia Letter Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I H : Type*} {r s : ℕ}

def RealColumns (A : Ens H r) := ∀ x j, conj (A x j) = A x j

theorem RealColumns.symmetric {A : Ens H r} (h : RealColumns A) (x y : H) :
    gram A x y = gram A y x := by
  unfold RealColumns at h
  simp only [gram,h]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem real_difference {A : Ens H r} {B : Ens H s} (a : RealColumns A) (b : RealColumns B) :
    symmetricDifference A B := fun x y => by rw [a.symmetric x y,b.symmetric x y]

theorem d_power (n : ℕ) : Dimer.d^n * Dimer.d^n = ((2 : ℂ)⁻¹)^n := by
  rw [←mul_pow,Dimer.d_sq]

variable [Fintype I] {E : I → I → Prop}

theorem bond_product (P Q : Drawing E) (x : Bits I) :
    Bonds.bond P.val x * Bonds.bond Q.val x =
      ((2:ℂ)⁻¹)^Fintype.card I * Columns.entry (duo P Q) (Bonds.flipped x) := by
  rw [←Columns.corner,←Columns.factor P.val Q.val (duo P Q) rfl,map_mul,eval_dimer,eval_dimer,
    Bonds.encoded,Bonds.encoded,mul_mul_mul_comm]
  rw [mul_mul_mul_comm (Dimer.d^_) (Bonds.signed x),Support.sign_cancel,mul_one,d_power]


theorem bond_synthesis {p : Perm I} (h : Allowed E p) :
    ∃ a : Coeff E, Support.synthesize a = Bonds.bond p := by
  let P : Drawing E := ⟨p,h⟩
  refine ⟨Pi.single P 1,?_⟩
  funext x
  rw [Support.synthesize,sum_eq_single_of_mem P (mem_univ _)]
  · rw [Pi.single_eq_same,one_mul]
  intro Q _ ne
  simp [ne]

variable [DecidableEq I]

theorem bond_mem {p : Perm I} (h : Allowed E p) :
    Bonds.bond p ∈ Support.span (Support.graph E) univ :=
  Support.physical_iff.mpr (bond_synthesis h)

theorem bond_invariant (p : Perm I) : Quantum.Invariant (vector (Bonds.bond p)) := by
  intro U d
  funext x j
  exact congrFun (Bonds.rotation p d) x

theorem bond_one (p q : Perm I) (w : Quantum.Word (Sites I)) (small : weight w ≤ 1) :
    read (vector (Bonds.bond p)) (matrix w) =
      read (vector (Bonds.bond q)) (matrix w) := by
  by_cases z : weight w = 0
  · have unit : w = fun _ => one := by
      funext i
      by_contra bad
      have m : i ∈ univ.filter (fun k => w k ≠ one) := mem_filter.mpr ⟨mem_univ i,bad⟩
      rw [card_eq_zero.mp z] at m
      exact notMem_empty _ m
    rw [unit,matrix_one,read_vector,read_vector,Bonds.bond_norm,Bonds.bond_norm]
  have x := split_weight (a := X) (by decide) w
  have y := split_weight (a := Y) (by decide) w
  have all := partition_weight w
  have o : other X w = 1 ∨ other Y w = 1 := by omega
  rcases o with k|k
  · rw [(bond_invariant p).cancel (by decide : X ≠ one) (.inl k),
      (bond_invariant q).cancel (by decide : X ≠ one) (.inl k)]
  rw [(bond_invariant p).cancel (by decide : Y ≠ one) (.inl k),
    (bond_invariant q).cancel (by decide : Y ≠ one) (.inl k)]

assert_kernel_only bond_product
assert_kernel_only bond_mem
assert_kernel_only bond_one
end
end TetraStereo.Clar.Six
