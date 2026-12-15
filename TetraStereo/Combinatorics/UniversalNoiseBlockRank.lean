import TetraStereo.Combinatorics.UniversalNoiseBlocks

/-! # Exact rank over every field, with arbitrary internal block geometry -/
namespace TetraStereo.Combinatorics.Universal.Noise.Layers
open Choice.Orbit.Cut Set
variable {S X Y : Type} {t : ℕ} (L : Layers S X t) (R : Layers S Y t)


theorem block_rank [Fintype S] [Fintype X] [Fintype Y] (K : Type) [Field K] :
    (incidence (joint L R) K).rank = Fintype.card S * (t+1) := by
  classical
  refine le_antisymm ((upper _ _).trans_eq (memory L R)) ?_
  obtain ⟨u,v,h⟩ := triangular L R
  let M := incidence (joint L R) K
  let P : Matrix (Index S t) X K := Matrix.of fun i x => if x = u i then 1 else 0
  have select (i : Index S t) (j : Index S t) :
      (P * M) i (v j) = if i.1 = j.1 ∧ i.2.val ≤ j.2.val then 1 else 0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (u i)]
    · simp [P,M,incidence,h]
    · intro x _ hx
      simp [P,hx]
    simp
  let col (j : Index S t) (y : Y) : K := if y = v j then 1 else 0
  have pick (i j : Index S t) :
      ∑ y, (P * M) i y * col j y = (P * M) i (v j) := by
    simp [col]
  let prev (j : Index S t) : Index S t := (j.1,⟨j.2.val-1,by omega⟩)
  let Q : Matrix Y (Index S t) K := Matrix.of fun y j =>
    col j y - if j.2.val = 0 then 0 else col (prev j) y
  have minor : P * M * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [Q,Matrix.of_apply,mul_sub,Finset.sum_sub_distrib,pick,select]
    by_cases z : j.2.val = 0
    · simp only [if_pos z,mul_zero,Finset.sum_const_zero,sub_zero]
      split_ifs <;> first | rfl | grind
    simp only [if_neg z,pick,select,prev]
    split_ifs <;> first | rfl | exact sub_zero _ | exact sub_self _ | grind
  have le := (Matrix.rank_mul_le_left (P*M) Q).trans (Matrix.rank_mul_le_right P M)
  rw [minor,Matrix.rank_one,Fintype.card_prod,Fintype.card_fin] at le
  exact le

assert_kernel_only block_rank
end TetraStereo.Combinatorics.Universal.Noise.Layers
