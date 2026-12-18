import TetraStereo.Combinatorics.UniversalMolClarPlaneReal
import TetraStereo.Combinatorics.UniversalMolClarFourAtoms
import TetraStereo.Combinatorics.UniversalMolClarLoopStarBase

/-! # Two fixed pure states invisible to every coplanar experiment -/
namespace TetraStereo.Clar.Plane
open Product Quantum Inertia Matching Finset
open scoped ComplexConjugate Classical
noncomputable section
variable {H : Type*}

def combo (p q : H) (t : ℂ) := vector fun j => Four.delta p j + t * Four.delta q j

theorem distinct {p q : H} (n : p ≠ q) :
    gram (combo p q Complex.I) ≠ gram (combo p q (-Complex.I)) := by
  intro h
  have k := congrArg Complex.im (congrFun (congrFun h p) q)
  simp [combo,Four.delta,gram,vector,n,n.symm] at k
  linarith

theorem eval_combo [Fintype H] (p q : H) (t : ℂ) (O : Obs H) :
    Quantum.read (combo p q t) O =
      O p p + t * O p q + conj t * O q p + conj t * t * O q q := by
  rw [combo,read_vector]
  simp only [form,Four.delta,map_add,map_mul,add_mul,mul_add,sum_add_distrib]
  simp [ite_mul,mul_ite,apply_ite (⇑(starRingEnd ℂ))]
  ring

theorem blind [Fintype H] (p q : H) {O : Obs H} (h : O p q = O q p) :
    Quantum.read (combo p q Complex.I) O = Quantum.read (combo p q (-Complex.I)) O := by
  rw [eval_combo,eval_combo,h,map_neg,Complex.conj_I]
  ring

variable {I : Type*} [Fintype I] {E : I → I → Prop}

theorem real_eye (P Q : Drawing E) :
    pull (code E) eye P Q = pull (code E) eye Q P := by
  simp only [pull,code,form_eye,Star.bond_real,mul_comm]

theorem pair_distinct (c : Chart E) {P Q : Drawing E} (n : P ≠ Q) :
    gram (encode (code E) (combo P Q Complex.I)) ≠
    gram (encode (code E) (combo P Q (-Complex.I))) := by
  rw [state_encode,state_encode]
  exact fun e => distinct n (Four.extend_inj c e)

theorem witness (c : Chart E) {P Q : Drawing E} (n : P ≠ Q) :
    ∃ U V : Ens (Bits I) 1, Support.Drawn E U ∧ Support.Drawn E V ∧
    energy U = 1 ∧ energy V = 1 ∧ gram U ≠ gram V ∧
    ∀ W : Row (Sites I), Flat W → Quantum.read U (effect W) = Quantum.read V (effect W) := by
  obtain ⟨u,_,a,b,diff⟩ := normalize_two _ _
    (by rw [compress,compress];exact blind P Q (real_eye P Q)) (pair_distinct c n)
  rw [read_energy] at a b
  refine ⟨_,_,encode_iff.mpr ⟨_,encode_scale _ _ _⟩,encode_iff.mpr ⟨_,encode_scale _ _ _⟩,
    Complex.ofReal_injective (a.trans Complex.ofReal_one.symm),
    Complex.ofReal_injective (b.trans Complex.ofReal_one.symm),diff,fun W w => ?_⟩
  rw [read_scale,read_scale,compress,compress,blind P Q (O := pull (code E) (effect W))
    (w.symm P.val Q.val)]

assert_kernel_only distinct
assert_kernel_only blind
assert_kernel_only pair_distinct
assert_kernel_only witness
end
end TetraStereo.Clar.Plane
