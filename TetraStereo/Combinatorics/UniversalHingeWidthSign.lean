import TetraStereo.Combinatorics.HexagonNormal

/-! # A signed combination of three sites is a scaled pole difference

A nonzero triple of real weights with zero sum has one nonzero
coefficient whose weak sign opposes the other two. Its magnitude is
exactly half the one-norm. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

theorem singleton_sign (a : Fin 3 → ℝ) (zero : ∑ j, a j = 0) (ne : a ≠ 0) :
    ∃ i, (0 < a i ∧ ∀ j, i ≠ j → a j ≤ 0) ∨
      (a i < 0 ∧ ∀ j, i ≠ j → 0 ≤ a j) := by
  have nz : ¬ (a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0) := by
    rintro ⟨h,g,f⟩
    apply ne
    funext i
    fin_cases i <;> simp [h,g,f]
  simp [Fin.sum_univ_succ] at zero
  simp [Fin.exists_fin_succ,Fin.forall_fin_succ]
  grind

theorem triangle_sign (a : Fin 3 → ℝ) (zero : ∑ j, a j = 0) (ne : a ≠ 0) :
    ∃ (i : Fin 3) (m : ℝ) (w : Fin 3 → ℝ),
      m ≠ 0 ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ w i = 0 ∧
      (∑ j, |a j|) = 2*|m| ∧ (∀ j, a j = m*((if i=j then 1 else 0) - w j)) := by
  obtain ⟨i,sign⟩ := singleton_sign a zero ne
  have nz : a i ≠ 0 := sign.elim (fun h => h.1.ne') (fun h => h.1.ne)
  let w := fun j => if i = j then 0 else -a j / a i
  have pos (j) : 0 ≤ w j := by
    unfold w
    split
    · exact le_rfl
    next e =>
      rcases sign with s|s
      · exact div_nonneg (neg_nonneg.mpr (s.2 j e)) s.1.le
      exact div_nonneg_of_nonpos (neg_nonpos.mpr (s.2 j e)) s.1.le
  have eq (j) : a j = a i * ((if i=j then 1 else 0) - w j) := by
    by_cases e : i=j
    · simp [w,e]
    simp only [w,if_neg e,zero_sub,neg_div,neg_neg]
    field_simp
  have total : (∑ j, w j) = 1 := by
    have f := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => eq j)
    rw [zero,← Finset.mul_sum,Finset.sum_sub_distrib] at f
    have g := (mul_eq_zero.mp f.symm).resolve_left nz
    simpa using (sub_eq_zero.mp g).symm
  refine ⟨i,a i,w,nz,pos,total,by simp [w],?_,eq⟩
  have ab (j) : |a j| = |a i| * ((if i=j then 1 else 0) + w j) := by
    by_cases e : i=j
    · simp [w,e]
    calc
      |a j| = |a i * ((if i=j then 1 else 0) - w j)| := congrArg abs (eq j)
      _ = _ := by rw [abs_mul,if_neg e,zero_sub,abs_neg,abs_of_nonneg (pos j),zero_add]
  rw [Finset.sum_congr rfl (fun j _ => ab j),← Finset.mul_sum,Finset.sum_add_distrib,total]
  simp
  ring

assert_kernel_only singleton_sign
assert_kernel_only triangle_sign
end
end TetraStereo.Combinatorics.Universal.Hinge
