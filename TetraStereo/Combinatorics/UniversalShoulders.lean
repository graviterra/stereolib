import TetraStereo.Combinatorics.UniversalJumps

/-!
# Independent E-shoulder tolerances for the three bridges

H, d and the individual shoulder tolerances have the same physical
unit. One matched E pair contributes twice its signed height. All
depths x below are half of the signed separation of the caps.
-/
namespace TetraStereo.Combinatorics.Universal.Overlap

theorem short (a b : ℝ) (ha : 0 ≤ a) :
    b ∈ (totals [a,a]).map abs ↔ b ∈ [0,2*a] := by
  have h : a+a = 2*a := by ring
  have hn : -a-a = -(2*a) := by ring
  simp [totals,h,hn,abs_of_nonneg ha]
  tauto

theorem long_signed (H d y : ℝ) :
    y ∈ totals [H,H,H,H+2*d] ↔
      y = 2*d ∨ y = 2*H-2*d ∨ y = 2*H+2*d ∨ y = 4*H+2*d ∨
      y = -(2*d) ∨ y = -(2*H-2*d) ∨ y = -(2*H+2*d) ∨ y = -(4*H+2*d) := by
  simp [totals]
  ring_nf
  grind

theorem long (H d b : ℝ) (hd : 0 < d) (hh : 4*d ≤ H) :
    b ∈ (totals [H,H,H,H+2*d]).map abs ↔ b ∈ C H d := by
  simp only [List.mem_map,long_signed,or_and_right,exists_or,exists_eq_left,
    abs_neg,abs_of_nonneg (show 0 ≤ 2*d by linarith),
    abs_of_nonneg (show 0 ≤ 2*H-2*d by linarith),abs_of_nonneg (show 0 ≤ 2*H+2*d by linarith),
    abs_of_nonneg (show 0 ≤ 4*H+2*d by linarith),C,List.mem_cons,List.not_mem_nil,or_false]
  grind

def allE (H d u v w : ℝ) : Prop :=
  ∃ x : ℝ, 0 ≤ x ∧ Reach u [H-d,H-d] x ∧ Reach v [H+d,H+d] x ∧ Reach w [H,H,H,H+2*d] x

theorem allE_iff (H d u v w : ℝ) (hd : 0 < d) (hh : 4*d ≤ H)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    allE H d u v w ↔
      d ≤ min u v + 2*w ∨ (2*d ≤ u+v ∧ 2*d ≤ max u v + 2*w) := by
  have hc : allE H d u v w ↔ close H d (2*u) (2*v) (4*w) := by
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    rw [absolute_iff u hu _ x hx,absolute_iff v hv _ x hx,absolute_iff w hw _ x hx]
    simp only [short (H-d) _ (by linarith),short (H+d) _ (by linarith),long H d _ hd hh,
      A,B,mul_add,mul_sub]
    norm_num
  rw [hc,close_iff _ _ _ _ _ hd hh (by linarith) (by linarith) (by linarith)]
  rcases le_total u v with h|h
  · rw [min_eq_left h,max_eq_right h,min_eq_left (by linarith : 2*u ≤ 2*v),
        max_eq_right (by linarith : 2*u ≤ 2*v)]
    constructor <;> rintro (z|⟨z,k⟩)
    all_goals first | exact Or.inl (by linarith) | exact Or.inr ⟨by linarith,by linarith⟩
  · rw [min_eq_right h,max_eq_left h,min_eq_right (by linarith : 2*v ≤ 2*u),
        max_eq_left (by linarith : 2*v ≤ 2*u)]
    constructor <;> rintro (z|⟨z,k⟩)
    all_goals first | exact Or.inl (by linarith) | exact Or.inr ⟨by linarith,by linarith⟩

/-- Physical units in Å for the fixed-projection example. -/
theorem threshold (ε : ℝ) (he : 0 ≤ ε) :
    allE (129/100) (1/100) ε ε ε ↔ 1/300 ≤ ε := by
  rw [allE_iff _ _ _ _ _ (by norm_num) (by norm_num) he he he,min_self,max_self]
  constructor
  · rintro (h|⟨h,_⟩) <;> linarith
  exact fun h => Or.inl (by linarith)

assert_kernel_only allE_iff
assert_kernel_only threshold
end TetraStereo.Combinatorics.Universal.Overlap
