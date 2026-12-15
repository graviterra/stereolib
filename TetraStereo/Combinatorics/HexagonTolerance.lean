import TetraStereo.Combinatorics.HexagonApprox

/-!
# Stability of the turn recurrence in three dimensions

Units are one ideal bond length. δ² bounds the errors of squared bond
lengths and outgoing scalar products. The proof needs only the internal
three-ray conditions and the squared two-step spans across a rung.
-/
namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section

open scoped InnerProductSpace
open TetraStereo.Combinatorics.HexagonAlignment

structure Approx (L : ℕ) (A X B : ℕ → V) (δ : ℝ) : Prop where
  first : ∀ i, i+2 ≤ L →
    Near (step A i) (step A (i+1)) (A (i+1) - X (i+1)) δ
  second : ∀ i, i+2 ≤ L →
    Near (step B i) (step B (i+1)) (B (i+1) - X (i+1)) δ
  across : ∀ i, i ≤ L → |‖A i - B i‖^2 - 8/3| ≤ 4*δ^2

variable {L : ℕ} {A X B : ℕ → V} {δ : ℝ}

private theorem Near.weight {u v g : V} (h : Near u v g δ) :
    ‖(v + -u) - (g + g)‖^2 ≤ 8/3 + 16*δ^2 := by
  obtain ⟨_,a⟩ := abs_le.mp h.u₂
  obtain ⟨_,b⟩ := abs_le.mp h.v₂
  obtain ⟨_,c⟩ := abs_le.mp h.g₂
  obtain ⟨d,_⟩ := abs_le.mp h.uv
  obtain ⟨_,e⟩ := abs_le.mp h.ug
  obtain ⟨f,_⟩ := abs_le.mp h.vg
  simp only [norm_sub_sq_real, norm_add_sq_real, norm_neg, inner_neg_right,
    inner_add_left, inner_add_right, inner_neg_left, real_inner_self_eq_norm_sq,
    real_inner_comm u v]
  linarith only [a,b,c,d,e,f]

def localAxis (A X : ℕ → V) (i : ℕ) :=
  axis (step A i) (step A (i+1)) (A (i+1) - X (i+1))

def offsetAt (A B : ℕ → V) (i : ℕ) :=
  (1/2:ℝ) • (A (i+1) - B (i+1))

private theorem Approx.alignment (h : Approx L A X B δ) (hd : 0 ≤ δ)
    (i : ℕ) (hi : i+2 ≤ L) :
    ‖localAxis A X i - offsetAt A B i‖ ≤ 4*δ ∧
    ‖offsetAt A B i - offsetAt A B (i+1)‖ ≤ 4*δ := by
  let a := A (i+1) - X (i+1)
  let b := B (i+1) - X (i+1)
  let p := step A (i+1)
  let q := step B (i+1)
  let r := -step A i
  let s := -step B i
  have hab : ‖a-b‖^2 = ‖A (i+1)-B (i+1)‖^2 := by
    rw [show a-b = A (i+1) - B (i+1) from sub_sub_sub_cancel_right ..]
  have hs : spans a b p q r s = ‖A (i+2)-B (i+2)‖^2 + ‖A i-B i‖^2 := by
    unfold spans
    rw [show a+p-(b+q) = A (i+2)-B (i+2) by unfold a p b q step; module,
        show a+r-(b+s) = A i-B i by unfold a b r s step; module]
  have hb : residual a b p q r s ≤ 56*δ^2 := by
    rw [alignment_identity, hs, hab]
    change _ + ‖(step A (i+1) + -step A i) - (a+a)‖^2 +
      ‖(step B (i+1) + -step B i) - (b+b)‖^2 - _ ≤ _
    unfold a b
    linarith only [(h.first i hi).weight, (h.second i hi).weight,
      (abs_le.mp (h.across (i+1) (by omega))).1, (abs_le.mp (h.across (i+2) hi)).2,
      (abs_le.mp (h.across i (by omega))).2]
  have h₁ : ‖p - q‖^2 ≤ 56*δ^2 := by
    unfold HexagonAlignment.residual at hb
    linarith only [hb,sq_nonneg ‖r-s‖,sq_nonneg ‖p+r-(a+b)‖,sq_nonneg ‖q+s-(a+b)‖]
  have h₂ : ‖p+r-(a+b)‖^2 ≤ 56*δ^2 := by
    unfold HexagonAlignment.residual at hb
    linarith only [hb,sq_nonneg ‖r-s‖,sq_nonneg ‖p-q‖,sq_nonneg ‖q+s-(a+b)‖]
  have half {v : V} (hv : ‖v‖^2 ≤ 56*δ^2) : ‖(-1/2:ℝ) • v‖ ≤ 4*δ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linarith only [hv,sq_nonneg δ]
  constructor
  · rw [show localAxis A X i - offsetAt A B i = (-1/2:ℝ) • (p+r-(a+b)) by
          unfold localAxis axis offsetAt a b p r; module]
    exact half h₂
  · rw [show offsetAt A B i - offsetAt A B (i+1) = (-1/2:ℝ) • (p-q) by
          unfold offsetAt p q step; module]
    exact half h₁

theorem Approx.axis_step (h : Approx L A X B δ) (hd : 0 ≤ δ)
    (i : ℕ) (hi : i+2 < L) :
    ‖localAxis A X (i+1) - localAxis A X i‖ ≤ 12*δ := by
  obtain ⟨a,b⟩ := h.alignment hd i hi.le
  have c := (h.alignment hd (i+1) hi).1
  rw [norm_sub_rev]
  have hc := norm_sub_le_norm_sub_add_norm_sub (localAxis A X i) (offsetAt A B i)
    (localAxis A X (i+1))
  have hd' := norm_sub_le_norm_sub_add_norm_sub (offsetAt A B i) (offsetAt A B (i+1))
    (localAxis A X (i+1))
  rw [norm_sub_rev] at c
  linarith only [a,b,c,hc,hd']

private theorem hand_eq (A X : ℕ → V) (i : ℕ) :
    hand A X i = decide (0 < det (step A i) (step A (i+1)) (A (i+1) - X (i+1))) := by
  unfold hand
  rw [show det (A i - A (i+1)) (A (i+2) - A (i+1)) (X (i+1) - A (i+1)) =
    det (step A i) (step A (i+1)) (A (i+1) - X (i+1)) by simp [det,step]; ring]

private theorem close {f g w z v : V} {b : Bool}
    (hd : 0 ≤ δ) (hδ : δ ≤ 1/1000)
    (hv : |‖v‖^2 - 1| ≤ δ^2)
    (hw : ‖w-z‖ ≤ 12*δ)
    (hf : ‖f - sense b • cp w v‖ ≤ δ/10)
    (hg : ‖g - sense b • cp z v‖ ≤ δ/10) : ‖f-g‖ ≤ 15*δ := by
  have hv' : ‖v‖ ≤ 101/100 := by
    nlinarith only [(abs_le.mp hv).2,pow_le_pow_left₀ hd hδ 2]
  have h₁ := norm_sub_le_norm_sub_add_norm_sub f (sense b • cp w v) g
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (sense b • cp w v) (sense b • cp z v) g
  rw [← smul_sub, ← cp_sub, norm_smul, Real.norm_eq_abs, sense_abs] at h₂
  rw [norm_sub_rev] at hg
  have h₃ := mul_le_mul coeff_le ((cp_le (w-z) v).trans
    (mul_le_mul hw hv' (norm_nonneg _) (by positivity))) (norm_nonneg _) (by norm_num)
  linarith only [h₁,h₂,h₃,hf,hg,hd]

theorem Approx.move (h : Approx L A X B δ) (hd : 0 ≤ δ) (ht : δ ≤ 1/1000)
    (i : ℕ) (hi : i+2 < L) :
    ‖step A (i+2) - (if hand A X i = hand A X (i+1) then
      (2/3:ℝ) • step A (i+1) - step A i else step A i)‖ ≤ 15*δ := by
  have hf := (h.first (i+1) hi).forward hd ht
  have hg := (h.first i hi.le).backward hd ht
  rw [← hand_eq] at hf hg
  have hw := h.axis_step hd i hi
  have hv := (h.first i hi.le).v₂
  split
  next eq =>
    rw [eq] at hg
    rw [show step A (i+2) - ((2/3:ℝ) • step A (i+1) - step A i) =
      (step A (i+2) - (1/3:ℝ) • step A (i+1)) -
      ((1/3:ℝ) • step A (i+1) - step A i) by module]
    exact close hd ht hv hw hf hg
  next ne =>
    have flip : sense (hand A X (i+1)) = -sense (hand A X i) := by
      revert ne
      cases hand A X i <;> cases hand A X (i+1) <;> simp [sense]
    rw [show step A (i+2) - step A i =
      (step A (i+2) - (1/3:ℝ) • step A (i+1)) -
      (-((1/3:ℝ) • step A (i+1) - step A i)) by module]
    apply close hd ht hv hw hf
    rw [flip, neg_smul, neg_sub_neg, norm_sub_rev]
    exact hg

assert_kernel_only Approx.axis_step
assert_kernel_only Approx.move

end

end TetraStereo.Combinatorics.HexagonStrip
