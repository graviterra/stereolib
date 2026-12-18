import TetraStereo.Combinatorics.UniversalMolClarAmend

/-! # One X site cannot add information

A perfect matching pairs equal stored bits. Adjacent Boolean
corners cannot both carry nonzero amplitudes, even for two
different perfect matchings.
-/
namespace TetraStereo.Clar.Stripe
open Finset Columns MvPolynomial Equiv Function
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P Q : Perm I}
  {f g : Poly (Sites I)} {y : Sites I → ℂ}

omit [Fintype I] in
theorem to_corner (h : ∀ j, y j ∈ grid) (n : ∀ j, y j ≠ 0) : ∃ z, y = pt z := by
  refine ⟨fun j => decide (y j = 1),funext fun j => ?_⟩
  have k := h j
  simp only [grid,mem_insert,mem_singleton] at k
  rcases k with e|e|e
  · simp [pt,e]
  · exact (n _ e).elim
  simp [pt,e]

theorem sign_prod {z : Bits I} (h : fits P z) : ∏ j, pt z j = 1 := by
  rw [Fintype.prod_sum_type,← Equiv.prod_comp P (fun j => pt z (.inl j)),←prod_mul_distrib]
  apply prod_eq_one
  intro j _
  simp only [pt,h j]
  cases z (.inr j) <;> simp

theorem exclusive (i : Sites I) (u v : Bits I)
    (hu : update y i (1:ℂ) = pt u) (hv : update y i (-1:ℂ) = pt v) :
    eval (pt u) (dimer P) * eval (pt v) (dimer Q) = 0 := by
  rw [eval_dimer,eval_dimer]
  split_ifs with p q
  · have a := sign_prod p
    have b := sign_prod q
    rw [←hu,←mul_prod_erase _ _ (mem_univ i),update_self,one_mul] at a
    rw [←hv,←mul_prod_erase _ _ (mem_univ i),update_self,neg_one_mul] at b
    have eq : ∏ j ∈ univ.erase i, update y i (1:ℂ) j =
        ∏ j ∈ univ.erase i, update y i (-1:ℂ) j := by
      apply prod_congr rfl
      intro j hj
      rw [update_of_ne (mem_erase.mp hj).1,update_of_ne (mem_erase.mp hj).1]
    rw [←eq,a] at b
    norm_num at b
  all_goals simp

theorem midpoint (h : Generated E f) (i : Sites I) (u v : Bits I)
    (hu : update y i (1:ℂ) = pt u) (hv : update y i (-1:ℂ) = pt v) :
    4 * eval (update y i 0) f = eval (pt u) f + eval (pt v) f := by
  unfold Generated at h
  induction h with
  | zero => simp
  | scale c _ ih => simp only [map_mul,eval_C]; linear_combination c * ih
  | add _ _ a b => simp only [map_add];linear_combination a + b
  | atom a =>
    obtain ⟨d,rfl⟩ := a
    have af (P : Perm I) := affine (thin_dimer P) i y
    have af' (P : Perm I) : eval (pt u) (dimer P) + eval (pt v) (dimer P) =
        2 * eval (update y i 0) (dimer P) := by
      rw [←hu,←hv]
      convert af P using 10
    let P := (pair d).1
    let Q := (pair d).2
    have k := congrArg₂ (· * ·) (af' P) (af' Q)
    rw [column,map_mul,map_mul,map_mul]
    change 4 * (eval _ (dimer P) * eval _ (dimer Q)) = _ * _ + _ * _
    linear_combination -k + exclusive (P := P) (Q := Q) i u v hu hv +
      exclusive (P := Q) (Q := P) i u v hu hv

assert_kernel_only midpoint

def weight (y : Sites I → ℂ) := (univ.filter fun i => y i = 0).card

theorem one (h : Generated E f) (k : Generated E g)
    (z : ∀ t, eval (pt t) f = eval (pt t) g) (gr : ∀ i, y i ∈ grid)
    (n : weight y ≤ 1) : eval y f = eval y g := by
  by_cases hz : ∃ i, y i = 0
  · obtain ⟨i,hi⟩ := hz
    have off (j) (ne : j ≠ i) : y j ≠ 0 := fun e =>
      ne (card_le_one.mp n j (mem_filter.mpr ⟨mem_univ _,e⟩) i (mem_filter.mpr ⟨mem_univ _,hi⟩))
    have corner (c : ℂ) (a : c ∈ grid) (b : c ≠ 0) : ∃ t, update y i c = pt t := by
      apply to_corner
      · intro j
        by_cases e : j = i
        · rwa [e,update_self]
        rw [update_of_ne e];exact gr _
      · intro j
        by_cases e : j = i
        · rwa [e,update_self]
        rw [update_of_ne e];exact off j e
    obtain ⟨u,hu⟩ := corner 1 (by simp [grid]) one_ne_zero
    obtain ⟨v,hv⟩ := corner (-1) (by simp [grid]) (by simp)
    have w : update y i 0 = y := by rw [←hi,update_eq_self]
    have r := (midpoint h i u v hu hv).trans
      ((congrArg₂ (·+·) (z u) (z v)).trans (midpoint k i u v hu hv).symm)
    rw [w] at r
    exact mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0) r
  obtain ⟨u,rfl⟩ := to_corner gr (not_exists.mp hz)
  exact z u

assert_kernel_only one

end
end TetraStereo.Clar.Stripe
