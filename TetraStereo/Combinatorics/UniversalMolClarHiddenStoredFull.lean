import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredRule

/-! # Measuring all available copies in one product setting -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch Stored
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {r : Bool}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

def allTouches (I : Type*) [Fintype I] (k : ℕ) :=
  touched (fun _ : Fin k × Sites I => false) (fun _ => true)

theorem batch_bill {F : Sites I → Bool → Bra} (D : (Fin k → Bits I) → ℝ)
    (p : Distribution (table F v)) :
    bill (Batch.segment false (fun _ => false) (fun _ => false)) (allTouches I k)
      (population (fun G => table G v) false (fun _ => false) (fun i => F i.2)
        (fun _ : Fin k × Sites I => false))
      (fun z : Fin k × Sites I → Bool => ⟨D (lane z) *
        population (fun G => table G v) false (fun _ => true) (fun i => F i.2) z,0⟩) =
      ⟨readSeries (table F v) D,allTouches I k⟩ := by
  have m : population (fun G => table G v) false (fun _ => false) (fun i => F i.2)
      (fun _ : Fin k × Sites I => false) = 1 := by
    refine prod_eq_one fun i _ => ?_
    change (∑ z ∈ Batch.segment false (fun _ => false) (fun _ => false), table F v z) = 1
    rw [root_segment,p.2]
  have e (z : Fin k × Sites I → Bool) :
      population (fun G => table G v) false (fun _ => true) (fun i => F i.2) z =
        ∏ i, table F v (lane z i) := by
    refine prod_congr rfl fun i _ => ?_
    change (∑ t ∈ Batch.segment false (fun _ => true) (lane z i), table F v t) = _
    rw [final_segment,sum_singleton]
  simp only [bill,m,e,root_segment,sum_const_zero,add_zero,mul_one]
  exact congrArg (fun a => Result.mk a (allTouches I k))
    (Fintype.sum_equiv (Equiv.curry (Fin k) (Sites I) Bool) _ _ (fun _ => rfl))

assert_kernel_only batch_bill

end
end TetraStereo.Clar.Hidden
