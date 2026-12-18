import TetraStereo.Combinatorics.UniversalMolClarMirrorLower
import TetraStereo.Combinatorics.UniversalMolClarXYZPauli

/-! # Three fixed Pauli settings are optimal against unrestricted competitors -/
namespace TetraStereo.Clar.Mirror
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section
open Product Matching Support
variable {I : Type*} {E : I → I → Prop} {W : Setting I}

def commonAxis (I : Type*) (U : Obs Bool) : Setting I := fun z i b => U b (z i)

theorem common_basis (I : Type*) {U : Obs Bool} (u : Unitary U) : Basis (commonAxis I U) := by
  refine ⟨fun _ _ => rfl,fun i s t => ?_⟩
  have eq := congrFun (congrFun u.rev s) t
  simp only [compose,lift,star,eye] at eq
  simp only [commonAxis,eq]
  split <;> simp_all

def zBasis (I : Type*) := commonAxis I eye
def xBasis (I : Type*) := commonAxis I xGate

theorem z_axis (I : Type*) : Basis (zBasis I) :=
  common_basis _ (by
    have e : adj (eye : Obs Bool) = eye := by funext i j;simp [star,eye,eq_comm]
    rw [Unitary,e,left_id])
theorem x_axis (I : Type*) : Basis (xBasis I) := common_basis _ (inverse gate_ortho)

variable [Fintype I] {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}
theorem table (h : Basis W) (A : Ens (Bits I) r) (z : Bits I) :
    Quantum.read A (effect (W z)) = gram (encode (analyse W) A) z z := by
  rw [read_effect,row_mass]
  simp only [encode,amplitude h]

theorem common_z (h : Agrees (zBasis I) A B) : SameZ A B := by
  intro z
  have e := h z
  have m : analyse (zBasis I) = eye := tens_eye
  rwa [table (z_axis I),table (z_axis I),m,encode_eye,encode_eye] at e

theorem common_x (h : Agrees (xBasis I) A B) : SameX A B := by
  intro z
  have e := h z
  rw [table (x_axis I),table (x_axis I)] at e
  exact e

theorem three (c : Chart E) (a : Drawn E A)
    (z : Agrees (zBasis I) A B) (x : Agrees (xBasis I) A B)
    (p : Agrees (XYZ.setting c) A B) : gram A = gram B := by
  apply XYZ.unrestricted c a (common_z z) (common_x x)
  funext y
  apply Complex.ofReal_injective
  rw [←Protocol.frequency_eq,←Protocol.frequency_eq]
  exact p y

def Sufficient (E : I → I → Prop) {n : ℕ} (W : Fin n → Setting I) :=
  ∀ {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s},
    Drawn E A → energy A = 1 → energy B = 1 → (∀ i, Agrees (W i) A B) → gram A = gram B

theorem sharp (c : Chart E) (n : 1 < Fintype.card (Drawing E)) :
    (∃ V : Fin 3 → Setting I, (∀ i, Basis (V i)) ∧ Sufficient E V) ∧
    (∀ V : Fin 2 → Setting I, (∀ i, Basis (V i)) → ¬ Sufficient E V) := by
  constructor
  · refine ⟨![zBasis I,xBasis I,XYZ.setting c],?_,fun {_ _ _ _} a _ _ h =>
      three c a (h 0) (h 1) (h 2)⟩
    intro i
    fin_cases i
    · exact z_axis _
    · exact x_axis _
    exact XYZ.physical_basis c
  intro V v q
  obtain ⟨P,Q,d⟩ := Fintype.one_lt_card_iff.mp n
  obtain ⟨x,y,a,b,f,ne,_,l,h,_⟩ := lower c d (v 0) (v 1)
  apply ne (q a b f ?_)
  intro i
  fin_cases i
  · exact l
  exact h

assert_kernel_only common_z
assert_kernel_only common_x
assert_kernel_only three
assert_kernel_only sharp
end
end TetraStereo.Clar.Mirror
