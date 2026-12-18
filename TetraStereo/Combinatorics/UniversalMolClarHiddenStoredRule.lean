import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredPool

/-! # A fixed repeated measurement is a decision on the full array of outcomes -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {r : Bool}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

def readSeries {K : Type*} [Fintype K] (P : K → ℝ) (D : (Fin k → K) → ℝ) :=
  ∑ z, D z * ∏ i, P (z i)

theorem series_step {K : Type*} [Fintype K] (P : K → ℝ)
    (D : K → (Fin k → K) → ℝ) :
    readSeries P (fun z : Fin (k+1) → K => D (z 0) (fun i => z i.succ)) =
      ∑ t, P t * readSeries P (D t) := by
  unfold readSeries
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => K)),Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Fin.prod_univ_succ]
  simp [Fin.consEquiv,mul_left_comm]

theorem Repeat.rule {W : Bits I → Product.Row (Sites I)} (h : Repeat W v w k x y) :
    ∃ D : (Fin k → Bits I) → ℝ, (∀ z, 0 ≤ D z ∧ D z ≤ 1) ∧
      readSeries (seen W v) D = x.accept ∧ readSeries (seen W w) D = y.accept := by
  induction h with
  | stop p lo hi =>
    exact ⟨fun _ => p,fun _ => ⟨lo,hi⟩,by simp [readSeries],by simp [readSeries]⟩
  | @more k A B _ ih =>
    choose D d a b using ih
    refine ⟨fun z => D (z 0) (fun i => z i.succ),fun _ => d _ _,?_,?_⟩
    · rw [series_step]
      simp only [a,mix,average]
    rw [series_step]
    simp only [b,mix,average]

assert_kernel_only series_step
assert_kernel_only Repeat.rule

end
end TetraStereo.Clar.Hidden
