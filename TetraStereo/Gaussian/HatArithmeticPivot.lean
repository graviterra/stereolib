import TetraStereo.Gaussian.HatArithmeticRows
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.Abel

/-!
# Graviterra — splitting the orbit of a tuple at one pivot

A vector x splits at a scalar a when x = a u and a linear functional
sends x back to a. Remove the component detected by that functional
from the other vectors. The pivot then has its full scalar-image orbit,
independently of all remaining coordinates.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Extension

variable {R V I : Type} [CommRing R] [AddCommGroup V] [Module R V]

def move (R : Type) [CommRing R] [Module R V] (s : Finset I) (x y : I → V) : Prop :=
  ∃ T : Module.End R V, ∀ i ∈ s, T (x i) = y i

def changeRow (V : Type) [AddCommGroup V] [Module R V] (j : I) (c : I → R) (hc : c j = 0) :
    (I → V) ≃ₗ[R] (I → V) where
  toFun x i := x i - c i • x j
  invFun y i := y i + c i • y j
  left_inv x := by funext i; simp [hc]
  right_inv y := by funext i; simp [hc]
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,smul_add]
    abel
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_sub]
    rw [smul_comm]

lemma change_apply (j : I) (c : I → R) (hc : c j = 0) (x : I → V) (i : I) :
    changeRow V j c hc x i = x i - c i • x j := rfl

lemma change_commutes (j : I) (c : I → R) (hc : c j = 0) (T : Module.End R V) (x : I → V) :
    changeRow V j c hc (T ∘ x) = T ∘ (changeRow V j c hc x) := by
  funext i
  simp only [change_apply,Function.comp_apply,map_sub,map_smul]

variable [DecidableEq I]

theorem pivot {s : Finset I} {j : I} (hj : j ∈ s) (x y : I → V)
    (a : R) (u : V) (l : V →ₗ[R] R) (hu : x j = a • u) (hl : l (x j) = a)
    (c : I → R) (hc : c j = 0) (zero : ∀ i ∈ s.erase j, l (changeRow V j c hc x i) = 0) :
    move R s x y ↔ (∃ z : V, a • z = y j) ∧
      move R (s.erase j) (changeRow V j c hc x) (changeRow V j c hc y) := by
  constructor
  · rintro ⟨T,hT⟩
    refine ⟨⟨T u,by rw [← map_smul,← hu,hT j hj]⟩,⟨T,?_⟩⟩
    intro i hi
    rw [change_apply,change_apply,map_sub,map_smul,hT j hj,hT i (Finset.mem_of_mem_erase hi)]
  rintro ⟨⟨z,hz⟩,T,hT⟩
  let F := T + l.smulRight (z-T u)
  have hj' : F (x j) = y j := by
    change T (x j) + l (x j) • (z - T u) = y j
    rw [hl,smul_sub,hz,hu,map_smul,add_comm,sub_add_cancel]
  refine ⟨F,fun i hi => ?_⟩
  by_cases he : i = j
  · exact he.symm ▸ hj'
  have hm := Finset.mem_erase.mpr ⟨he,hi⟩
  have h : F (changeRow V j c hc x i) = changeRow V j c hc y i := by
    change T _ + l _ • (z-T u) = _
    rw [hT i hm,zero i hm,zero_smul,add_zero]
  rw [change_apply,change_apply,map_sub,map_smul,hj'] at h
  exact (sub_add_cancel _ (c i • y j)).symm.trans
    ((congrArg (· + c i • y j) h).trans (sub_add_cancel _ _))

#print axioms change_commutes
#print axioms pivot

end Graviterra.Hat.Arithmetic.Extension
