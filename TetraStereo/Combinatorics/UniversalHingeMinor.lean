import TetraStereo.Combinatorics.UniversalHingeMinorBounds
import Mathlib.Tactic.FieldSimp

/-!
# The four-branch obstruction with an explicit distortion gap

For every rational K below the square root of two, lengths can be
chosen from a strict rational metric on all labels so no realization in
any real inner product space respects even the one-sided edge intervals
[D, K D]. The graph may contain arbitrarily many additional edges. The
obstruction already follows from the four branches and their joins.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Minor

variable {I : Type} {G : I → I → Prop}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem opposite (a b c d : E) :
    ‖a-c‖^2 + ‖b-d‖^2 ≤ ‖a-b‖^2 + ‖a-d‖^2 + ‖c-b‖^2 + ‖c-d‖^2 := by
  have e : ‖a-c‖^2 + ‖b-d‖^2 + ‖a+c-(b+d)‖^2 =
      ‖a-b‖^2 + ‖a-d‖^2 + ‖c-b‖^2 + ‖c-d‖^2 := by
    simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_left,inner_add_right]
    ring
  exact e ▸ le_add_of_nonneg_right (sq_nonneg _)

private theorem gap {k t : ℝ} (e : 100*t = 2-k^2) (pos : 0 < t) (cap : k ≤ 2)
    (small : t ≤ 1) : 2*(k+4*t)^2 < (2-5*t)^2 := by
  linarith [mul_le_mul_of_nonneg_right cap pos.le,mul_le_mul_of_nonneg_right small pos.le]

private theorem excluded (p : Color → E) (k : ℝ) (δ ε : ℚ)
    (size : (δ : ℝ) ≤ 1/100) (viol : 2*(k+4*δ)^2 < (2-5*(δ : ℝ))^2)
    (bounds : ∀ i j, i ≠ j → (cost δ ε i j : ℝ) - 4*δ ≤ ‖p i-p j‖ ∧
      ‖p i-p j‖ ≤ k * (cost δ ε i j : ℝ) + 4*δ) : False := by
  have diagonal (i j : Color) (ne : i ≠ j) (eq : i.val % 2 = j.val % 2) :
      (2-5*(δ : ℝ))^2 ≤ ‖p i-p j‖^2 := by
    have h := (bounds i j ne).1
    rw [cost,if_neg ne,if_pos eq] at h
    push_cast at h
    rw [sq,sq]
    exact mul_self_le_mul_self (by linarith) (by linarith)
  have side (i j : Color) (ne : i ≠ j) (neq : i.val % 2 ≠ j.val % 2) :
      ‖p i-p j‖^2 ≤ (k+4*δ)^2 := by
    have h := (bounds i j ne).2
    rw [cost,if_neg ne,if_neg neq] at h
    push_cast at h
    rw [sq,sq]
    exact mul_self_le_mul_self (norm_nonneg _) (by linarith)
  linarith only [viol,opposite (p 0) (p 1) (p 2) (p 3),
    diagonal 0 2 (by decide) rfl,diagonal 1 3 (by decide) rfl,
    side 0 1 (by decide) (by decide),side 0 3 (by decide) (by decide),
    side 2 1 (by decide) (by decide),side 2 3 (by decide) (by decide)]

def margin (K : ℚ) := (2-K^2)/100

def scale (K : ℚ) (B : ℕ) := margin K / ((B : ℚ)+1)

variable [DecidableEq I]

theorem separated {M : K4 G} {B : ℕ} (b : M.Radius B)
    (K : ℚ) (lo : 1 ≤ K) (hi : K^2 < 2) :
    StrictTable (table M.color (margin K) (scale K B)) ∧
    ∀ p : I → E, ¬ Fits G (table M.color (margin K) (scale K B)) K p := by
  have hd : 0 < margin K := by unfold margin; linarith
  have small : margin K ≤ 1/100 := by unfold margin; nlinarith
  have he : 0 < scale K B := by unfold scale; positivity
  have le : scale K B ≤ margin K := by
    unfold scale
    exact div_le_self hd.le (by simp)
  have good := table_strict M.color hd he le (by linarith)
  refine ⟨good,fun p h => ?_⟩
  have budget : (B : ℝ)*(scale K B : ℝ) ≤ margin K := by
    have q : (B : ℚ)*scale K B ≤ margin K := by
      have eq : ((B : ℚ)+1)*scale K B = margin K := by
        unfold scale
        field_simp
      linarith
    exact_mod_cast q
  have cap : (K : ℝ) ≤ 2 := by exact_mod_cast (show K ≤ 2 from by nlinarith)
  have pos : 0 ≤ (K : ℝ) := by exact_mod_cast (show 0 ≤ K from by linarith)
  have t : (margin K : ℝ) ≤ 1/100 := by
    unfold margin
    push_cast
    nlinarith [show (1:ℝ) ≤ K from by exact_mod_cast lo]
  apply excluded (fun i => p (M.root i)) K (margin K) (scale K B) t
  · exact gap (by unfold margin; push_cast; ring) (by exact_mod_cast hd) cap (by linarith)
  exact root_bounds b good h pos cap he.le budget

universe u

theorem obstruction (M : K4 G) (K : ℚ) (lo : 1 ≤ K) (hi : K^2 < 2) :
    ∃ D : I → I → ℚ, StrictTable D ∧
      ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (p : I → F),
        ¬ Fits G D K p := by
  obtain ⟨B,b⟩ := M.radius
  exact ⟨_,(separated (E := ℝ) b K lo hi).1,fun F _ _ => (separated (E := F) b K lo hi).2⟩

theorem exact_obstruction (M : K4 G) :
    ∃ D : I → I → ℚ, StrictTable D ∧
      ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (p : I → F),
        ¬ ∀ x y, G x y → ‖p x-p y‖ = (D x y : ℝ) := by
  obtain ⟨D,h,g⟩ := obstruction.{u} M 1 le_rfl (by norm_num)
  refine ⟨D,h,fun F _ _ p fit => g F p fun x y e => ?_⟩
  simp [fit x y e]

theorem robust_obstruction (M : K4 G) :
    ∃ D : I → I → ℚ, StrictTable D ∧
      ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (p : I → F),
        ¬ ∀ x y, G x y → |‖p x-p y‖ - (D x y : ℝ)| ≤ 17/100 * (D x y : ℝ) := by
  obtain ⟨D,h,g⟩ := obstruction.{u} M (117/83) (by norm_num) (by norm_num)
  refine ⟨D,h,fun F _ _ p fit => g F (fun i => (100/83:ℝ) • p i) fun x y e => ?_⟩
  obtain ⟨a,b⟩ := abs_le.mp (fit x y e)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  push_cast
  constructor <;> linarith

assert_kernel_only opposite
assert_kernel_only separated
assert_kernel_only obstruction
assert_kernel_only exact_obstruction
assert_kernel_only robust_obstruction

end TetraStereo.Combinatorics.Universal.Hinge.Minor
