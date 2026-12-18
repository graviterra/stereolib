import TetraStereo.Combinatorics.UniversalMolClarOuterLower
import TetraStereo.Combinatorics.UniversalMolClarMirrorThree
import TetraStereo.Combinatorics.UniversalMolClarSupportWitness

/-! # Optimal scalar readout without an assumption on the competitor -/
namespace TetraStereo.Clar.Outer
open Finset Quantum Matching Support Four Inertia
open scoped Classical ComplexConjugate
noncomputable section
open Mirror Product
variable {I : Type*} [Fintype I] {E : I → I → Prop} {r : ℕ}

def chance (w : Row (Sites I)) : Reading I where
  toFun X := (Quantum.pair X (effect w)).re
  map_add' X Y := by simp [Quantum.pair,add_mul,sum_add_distrib]
  map_smul' t X := by simp [Quantum.pair,←Complex.coe_smul,←mul_sum,mul_assoc]

def bad (W : Setting I) (P : Bits I → Prop) : Reading I :=
  ∑ x, if P x then 0 else chance (W x)

theorem read_bad {W : Setting I} (h : Basis W) (P : Bits I → Prop)
    (A : Ens (Bits I) r) : bad W P (gram A) = leak P (encode (analyse W) A) := by
  rw [bad,LinearMap.sum_apply,leak]
  apply sum_congr rfl
  intro x _
  split
  · rfl
  change (Quantum.read A (effect (W x))).re = _
  rw [Mirror.table h,row_mass,Complex.ofReal_re]

def test (E : I → I → Prop) : Reading I :=
  bad (zBasis I) (Admissible (graph E) univ) + bad (xBasis I) (fun x => magnet x = 0)

theorem exact_test (c : Chart E) (A : Ens (Bits I) r) :
    test E (gram A) = 0 ↔ Drawn E A := by
  have t : analyse (zBasis I) = eye := tens_eye
  rw [test,LinearMap.add_apply,read_bad (z_axis I),t,encode_eye,read_bad (x_axis I),chart_test c]
  rfl

def panel (c : Chart E) (S : Finset (Bits I)) : Option ↥S → Reading I :=
  fun i => Option.elim i (test E) (fun z => XYZ.observe c z.val)

theorem complete (c : Chart E) {S : Finset (Bits I)}
    (h : Four.Complete E (fun z : ↥S => XYZ.observe c z.val)) :
    Complete E (panel c S) := by
  intro X k Y q e
  obtain ⟨r,A,a,u,rfl⟩ := k
  obtain ⟨s,B,b,rfl⟩ := q
  have w : test E (gram A) = test E (gram B) := e none
  have d := (exact_test c B).mp (w.symm.trans ((exact_test c A).mpr a))
  exact h _ ⟨_,_,a,u,rfl⟩ _ ⟨_,_,d,b,rfl⟩ fun z => e (some z)

theorem minimum (c : Chart E) (ne : Nonempty (Drawing E)) :
    ∃ S : Finset (Bits I), Fintype.card (Option ↥S) = Fintype.card (Drawing E)^2 ∧
      Complete E (panel c S) := by
  obtain ⟨S,n,h⟩ := XYZ.minimum c
  refine ⟨S,?_,complete c h⟩
  have n1 : 1 ≤ Fintype.card (Drawing E) ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Fintype.card_pos_iff.mpr ne).ne')
  rw [Fintype.card_option,Fintype.card_coe,n,Nat.sub_add_cancel n1]

assert_kernel_only read_bad
assert_kernel_only exact_test
assert_kernel_only minimum
end
end TetraStereo.Clar.Outer
