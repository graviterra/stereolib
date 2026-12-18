import TetraStereo.Combinatorics.UniversalMolClarSixPureOrders

/-! # The largest Pauli separation on the entire disk

The normalized pure circle supplies a bound on both signed
diagonals of the two-dimensional response vector. The same
bound therefore applies to all coherences by linearity.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Six Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {r s : ℕ} {A : Ens State r} {B : Ens State s} {x y : ℝ} {z w : ℂ}

theorem read_distance (p : Pauli) :
    ‖read A (matrix p) - read B (matrix p)‖ = |query p (gram A) - query p (gram B)| := by
  rw [←apply_probe,←apply_probe,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rfl

theorem circle_bound (p : Pauli) {u : ℂ} (k : u * conj u = 1) :
    |query p (gram (Circle.ensemble 1)) - query p (gram (Circle.ensemble u))| ≤
      (23 * 2^19 : ℝ)⁻¹ * max |(1 : ℂ).im-u.im| |(1 : ℂ).re-u.re| := by
  rw [←read_distance]
  exact (Circle.optimal_word (u := 1) (by simp) k).2 ⟨p,rfl⟩

theorem slopes (p : Pauli) : |realSlope (query p)| + |imagSlope (query p)| ≤ 1 / 2^22 := by
  have m := circle_bound p (u := Complex.I) (by simp)
  have n := circle_bound p (u := -Complex.I) (by simp)
  rw [response_circle,response_circle] at m n
  norm_num [abs_le] at m n
  rw [abs_eq_max_neg,abs_eq_max_neg]
  cases le_total (realSlope (query p)) (-realSlope (query p)) with
  | inl z => rw [max_eq_right z];rcases le_total (imagSlope (query p)) (-imagSlope (query p)) with i|i
             · rw [max_eq_right i];linarith
             rw [max_eq_left i];linarith
  | inr z => rw [max_eq_left z];rcases le_total (imagSlope (query p)) (-imagSlope (query p)) with i|i
             · rw [max_eq_right i];linarith
             rw [max_eq_left i];linarith

theorem distance_formula (a : gram A = block x y z) (b : gram B = block x y w) (p : Pauli) :
    ‖read A (matrix p) - read B (matrix p)‖ =
      |(z.re-w.re) * realSlope (query p) + (z.im-w.im) * imagSlope (query p)| := by
  rw [read_distance,a,b,response _ x y z,response _ x y w]
  congr 1
  ring

theorem word_bound (a : gram A = block x y z) (b : gram B = block x y w) (p : Pauli) :
    ‖read A (matrix p) - read B (matrix p)‖ ≤ max |z.re-w.re| |z.im-w.im| / 2^22 := by
  rw [distance_formula a b]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ |z.im-w.im|) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right |z.re-w.re| _) (abs_nonneg _))).trans
  rw [←mul_add,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (slopes p) ((abs_nonneg _).trans (le_max_left _ _))

theorem maximum (a : gram A = block x y z) (b : gram B = block x y w) :
    IsGreatest (Set.range fun p : Pauli => ‖read A (matrix p) - read B (matrix p)‖)
      (max |z.re-w.re| |z.im-w.im| / 2^22) := by
  refine ⟨?_,?_⟩
  · have test_gap (k : Bool) :
        ‖read A (matrix (Circle.test k)) - read B (matrix (Circle.test k))‖ =
          (if k then |z.re-w.re| else |z.im-w.im|) / 2^22 := by
      rw [read_distance,a,b]
      change |test k _ - test k _| = _
      rw [test_block,test_block,←sub_div,←neg_sub,abs_div,abs_neg,neg_sub_neg,abs_of_pos (by norm_num : (0:ℝ) < 2^22)]
      cases k <;> rfl
    rcases le_total |z.re-w.re| |z.im-w.im| with l|l
    · exact ⟨Circle.test false,by rw [max_eq_right l];exact test_gap false⟩
    exact ⟨Circle.test true,by rw [max_eq_left l];exact test_gap true⟩
  rintro _ ⟨p,rfl⟩
  exact word_bound a b p

assert_kernel_only slopes
assert_kernel_only maximum
end
end TetraStereo.Clar.Patch50.Rigidity
