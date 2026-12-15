import TetraStereo.Combinatorics.UniversalPackingStress

/-!
# The support function of the loaded sites

A balanced signed load on nonacute bonds stays balanced after taking
absolute values. At a maximum of any linear functional this forces
every loaded neighbor into the same level set. A second height function
then detects a nonzero force on that level.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace

variable {I : Type} [Fintype I] {p : I → V} {w : I → I → ℝ}

theorem absolute_balance {i : I}
    (ha : ∀ j k, w i j ≠ 0 → w i k ≠ 0 → j ≠ k → ⟪p j-p i,p k-p i⟫_ℝ ≤ 0)
    (eq : ∑ j, w i j • (p j-p i) = 0) :
    ∑ j, |w i j| • (p j-p i) = 0 := by
  classical
  let v (j : I) : V := if w i j = 0 then 0 else p j-p i
  have k : ∀ j l, j ≠ l → ⟪v j,v l⟫_ℝ ≤ 0 := by
    intro j l ne
    by_cases a : w i j = 0
    · simp [v,a]
    by_cases b : w i l = 0
    · simp [v,b]
    simpa [v,a,b] using ha j l a b ne
  have a : ∑ j, w i j • v j = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) eq
    intro j _
    by_cases h : w i j = 0 <;> simp [v,h]
  have b := nonacute_abs_sum k Finset.univ (w i)
  rw [a,norm_zero] at b
  refine Eq.trans (Finset.sum_congr rfl ?_) (norm_eq_zero.mp (b.antisymm (norm_nonneg _)))
  intro j _
  by_cases h : w i j = 0 <;> simp [v,h]

theorem balanced_level {i : I} (f : V →ₗ[ℝ] ℝ)
    (ha : ∀ j k, w i j ≠ 0 → w i k ≠ 0 → j ≠ k → ⟪p j-p i,p k-p i⟫_ℝ ≤ 0)
    (eq : ∑ j, w i j • (p j-p i) = 0)
    (top : ∀ j, w i j ≠ 0 → f (p j) ≤ f (p i)) :
    ∀ j, w i j ≠ 0 → f (p j) = f (p i) := by
  have h := congrArg f (absolute_balance ha eq)
  simp only [map_sum,map_smul,map_sub,smul_eq_mul,map_zero] at h
  intro j hj
  by_contra e
  have lt : ∑ k, |w i k| * (f (p k)-f (p i)) < 0 := by
    refine Finset.sum_neg' (fun k _ => ?_)
      ⟨j,Finset.mem_univ j,mul_neg_of_pos_of_neg (abs_pos.mpr hj)
        (sub_neg.mpr ((top j hj).lt_of_ne e))⟩
    by_cases a : w i k = 0
    · simp [a]
    exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (sub_nonpos.mpr (top k a))
  exact lt.ne h

theorem force_maximum (hp : Function.Injective p)
    (loop : ∀ i, w i i = 0) (paired : ∀ i j, w i j ≠ 0 → w j i ≠ 0)
    (ha : ∀ i j k, w i j ≠ 0 → w i k ≠ 0 → j ≠ k → ⟪p j-p i,p k-p i⟫_ℝ ≤ 0)
    (ex : ∃ i j, w i j ≠ 0) (f : V →ₗ[ℝ] ℝ) :
    ∃ i, (∑ j, w i j • (p j-p i)) ≠ 0 ∧
      ∀ k l, w k l ≠ 0 → f (p k) ≤ f (p i) := by
  classical
  let s := Finset.univ.filter fun i => ∃ j, w i j ≠ 0
  have mem (i : I) : i ∈ s ↔ ∃ j, w i j ≠ 0 := by simp [s]
  obtain ⟨a,load⟩ := ex
  obtain ⟨k,hk,best⟩ := s.exists_max_image (fun i => f (p i)) ⟨a,(mem a).mpr load⟩
  let t := s.filter fun i => f (p i) = f (p k)
  obtain ⟨d,hd⟩ := height_injective hp
  obtain ⟨i,hi,top⟩ := t.exists_max_image (fun i => ⟪d,p i⟫_ℝ)
    ⟨k,Finset.mem_filter.mpr ⟨hk,rfl⟩⟩
  obtain ⟨si,fi⟩ := Finset.mem_filter.mp hi
  have bound (j : I) (hj : j ∈ s) : f (p j) ≤ f (p i) := (best j hj).trans_eq fi.symm
  refine ⟨i,?_,fun j l h => bound j ((mem j).mpr ⟨l,h⟩)⟩
  intro bal
  have neighbor (j : I) (h : w i j ≠ 0) : j ∈ s := (mem j).mpr ⟨i,paired i j h⟩
  have level := balanced_level f (ha i) bal (fun j h => bound j (neighbor j h))
  refine exposed_force d (ha i) ((mem i).mp si) ?_ bal
  intro j e
  have hj : j ∈ t := Finset.mem_filter.mpr ⟨neighbor j e,(level j e).trans fi⟩
  exact lt_of_le_of_ne (top j hj) (fun bad => e (by rw [hd bad,loop]))

assert_kernel_only absolute_balance
assert_kernel_only balanced_level
assert_kernel_only force_maximum
end TetraStereo.Combinatorics.Universal.Packing
