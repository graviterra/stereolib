import TetraStereo.Combinatorics.UniversalMolClarMirrorUnitary

/-! # Common conjugation symmetry of two qubit bases

The second basis expressed in the first has two columns whose
off-diagonal projector entries are opposites. A single phase makes
both columns invariant, at the level of effects, under conjugation.
-/

namespace TetraStereo.Clar.Mirror
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {H J : Type*}
structure Compatible (D : Obs H) (k : H → ℂ) : Prop where
  unit : ∀ i, conj (k i) * k i = 1
  exchange : ∀ i j x, conj (k i) * k j * (conj (D i x) * D j x) = conj (D j x) * D i x

theorem correction (c : ℂ) : ∃ s, conj s * s = 1 ∧ s * c = conj c := by
  by_cases ne : c = 0
  · exact ⟨1,by simp [ne]⟩
  refine ⟨conj c / c,?_,div_mul_cancel₀ _ ne⟩
  rw [map_div₀,starRingEnd_self_apply,div_mul_div_comm,mul_comm c,div_self]
  simp [ne]

theorem qubit (D : Obs Bool) (h : Unitary D) : ∃ k, Compatible D k := by
  let f (x) := conj (D false x) * D true x
  obtain ⟨s,p,m⟩ := correction (f false)
  have t : f true = -f false := by
    apply eq_neg_of_add_eq_zero_left
    have e := congrFun (congrFun h.orthogonal.2 false) true
    simpa only [pull,form_eye,Fintype.sum_bool,scaled,eye,Bool.false_eq_true,
      if_false,mul_zero] using e
  have a (x) : s * f x = conj (D true x) * D false x := by
    have r : s * f x = conj (f x) := by cases x; exact m;rw [t,map_neg,mul_neg,m]
    simpa [f,mul_comm] using r
  refine ⟨fun i => if i then s else 1,fun i => ?_,fun i j x => ?_⟩
  · cases i <;> simp [p]
  cases i <;> cases j
  · simp
  · simpa [f] using a x
  · simpa [f,mul_comm] using congrArg (⇑(starRingEnd ℂ)) (a x)
  simp [p]

variable [Fintype J]
def phases (k : J → H → ℂ) (x : J → H) := ∏ i, k i (x i)

theorem product (D : J → Obs H) (k : J → H → ℂ) (g : ∀ j, Compatible (D j) (k j)) :
    Compatible (tens D) (phases k) := by
  constructor
  · intro i
    rw [phases,map_prod,←prod_mul_distrib]
    exact prod_eq_one (fun j _ => (g j).unit _)
  intro i j x
  simp only [tens,phases,map_prod,←prod_mul_distrib]
  exact prod_congr rfl fun a _ => (g a).exchange _ _ _

variable [DecidableEq J]
theorem common {A B : J → Obs Bool} (h : ∀ i, Unitary (A i)) (g : ∀ i, Unitary (B i)) :
    ∃ k, Compatible (compose (adj (tens A)) (tens B)) k := by
  rw [tensor_adj,compose_tens]
  choose k m using fun i => qubit _ ((h i).back.then_apply (g i))
  exact ⟨phases k,product _ k m⟩

assert_kernel_only qubit
assert_kernel_only product
assert_kernel_only common
end
end TetraStereo.Clar.Mirror
