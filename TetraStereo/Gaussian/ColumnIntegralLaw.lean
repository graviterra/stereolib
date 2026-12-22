import TetraStereo.Gaussian.ScalarColumnLaw
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-!
# Graviterra — the observed law predicted by a measurable local degree

Use zero for infinite degree, just as the zero minimal polynomial has
natural degree zero. The finite points are indexed by degree minus one.
The positive-part formula needs only finite sums under the integral.
-/

noncomputable section
namespace Graviterra.ColumnIntegral
open Set ScalarIteration MeasureTheory
open scoped Function

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (d : Ω → ℕ) (hd : ∀ k, MeasurableSet {ω | d ω = k})

def law : DegreeLaw where
  mass i := μ.real {ω | d ω = i+1}
  infinity := μ.real {ω | d ω = 0}
  finite_nonneg := fun _ => measureReal_nonneg
  infinity_nonneg := measureReal_nonneg
  total := by
    let s := fun i : ℕ => {ω | d ω = i+1}
    have hm : ∀ i, MeasurableSet (s i) := fun i => hd (i+1)
    have disj : Pairwise (Disjoint on s) := by
      intro i j ne
      apply Set.disjoint_left.mpr
      intro ω h k
      exact ne (Nat.succ.inj ((show d ω = i+1 from h).symm.trans k))
    have union : (⋃ i, s i) = {ω | d ω = 0}ᶜ := by
      ext ω
      rw [mem_iUnion,mem_compl_iff,mem_setOf_eq]
      exact ⟨fun ⟨i,h⟩ => (show d ω = i+1 from h) ▸ Nat.succ_ne_zero i,
        Nat.exists_eq_succ_of_ne_zero⟩
    rw [← probReal_compl_eq_one_sub (hd 0),← union]
    change HasSum (fun i => μ.real (s i)) (μ (⋃ i, s i)).toReal
    rw [measure_iUnion disj hm,ENNReal.tsum_toReal_eq (fun i => measure_ne_top μ (s i))]
    exact (summable_measure_toReal hm disj).hasSum

def cost (d n : ℕ) : ℝ :=
  if d = 0 then 0 else max ((n:ℝ)+1-(d:ℝ)) 0

omit [MeasurableSpace Ω] in
theorem expand (ω : Ω) (n : ℕ) :
    cost (d ω) n = ∑ i ∈ Finset.range n,
      ((n:ℝ)-(i:ℝ)) * ({x | d x = i+1}.indicator (1 : Ω → ℝ) ω) := by
  by_cases h : d ω = 0
  · simp [cost,Set.indicator,h]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
  have succ (i : ℕ) : k.succ = i+1 ↔ k = i := ⟨Nat.succ.inj,congrArg Nat.succ⟩
  simp only [cost,hk,Nat.succ_ne_zero,if_false,Nat.cast_succ,add_sub_add_right_eq_sub,
    Set.indicator,mem_setOf_eq,succ,Pi.one_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_range]
  split
  · next a => exact max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr a.le))
  · next a => exact max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_gt a)))

include hd
theorem transform (n : ℕ) :
    Integrable (fun ω => cost (d ω) n) μ ∧
    (∫ ω, cost (d ω) n ∂μ) = (law μ d hd).transform n := by
  let f := fun (i : ℕ) (ω : Ω) =>
    ((n:ℝ)-(i:ℝ)) * ({x | d x = i+1}.indicator (1 : Ω → ℝ) ω)
  have hi (i : ℕ) (_ : i ∈ Finset.range n) : Integrable (f i) μ :=
    ((integrable_const (1:ℝ)).indicator (hd (i+1))).const_mul _
  have e : (fun ω => cost (d ω) n) = fun ω => ∑ i ∈ Finset.range n, f i ω :=
    funext fun ω => expand d ω n
  rw [e]
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [integral_const_mul,integral_indicator_one (hd (i+1))]
  rfl

#print axioms law
#print axioms expand
#print axioms transform

end Graviterra.ColumnIntegral
end
