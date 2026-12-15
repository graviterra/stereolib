import TetraStereo.Combinatorics.UniversalHingeMinorBase

/-! # Transporting distorted edge constraints to the four roots -/
namespace TetraStereo.Combinatorics.Universal.Hinge.Minor

variable {I : Type} {G : I → I → Prop} {D : I → I → ℚ}
variable {E : Type*} [NormedAddCommGroup E]
variable {p : I → E} {K : ℝ} {x y : I}

def Fits (G : I → I → Prop) (D : I → I → ℚ) (K : ℝ) (p : I → E) : Prop :=
  ∀ x y, G x y → (D x y : ℝ) ≤ ‖p x-p y‖ ∧ ‖p x-p y‖ ≤ K * (D x y : ℝ)

theorem Fits.edge (h : Fits G D K p) (strict : StrictTable D) (adj : adjacent G x y) :
    (D x y : ℝ) ≤ ‖p x-p y‖ ∧ ‖p x-p y‖ ≤ K * (D x y : ℝ) := by
  rcases adj with g|g
  · exact h x y g
  rw [strict.symm,norm_sub_rev]
  exact h y x g

private theorem triangle (a b c : E) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

variable [DecidableEq I] {f : I → Color} {δ ε : ℚ} {n B : ℕ}

theorem Walk.bound (h : Walk G f x y n) (strict : StrictTable (table f δ ε))
    (fits : Fits G (table f δ ε) K p) (hK : 0 ≤ K) (he : 0 ≤ ε) :
    ‖p x-p y‖ ≤ (n : ℝ)*K*ε := by
  induction h with
  | nil => simp
  | @step y z n _ adj eq ih =>
    have e : ‖p y-p z‖ ≤ K*ε := by
      apply le_trans (fits.edge strict adj).2
      apply mul_le_mul_of_nonneg_left _ hK
      have b : table f δ ε y z ≤ ε := by
        simp only [table,cost,eq,↓reduceIte]
        split <;> simp [he]
      exact_mod_cast b
    apply le_trans (triangle _ (p y) _)
    push_cast
    linarith

private theorem radius_le (hK : 0 ≤ K) (cap : K ≤ 2) (he : 0 ≤ ε)
    (budget : (B : ℝ)*ε ≤ δ) (le : n ≤ B) : (n : ℝ)*K*ε ≤ 2*δ := by
  have a : (n : ℝ) ≤ B := by exact_mod_cast le
  have b : (n : ℝ)*K ≤ (B : ℝ)*2 :=
    mul_le_mul a cap hK (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ ε from by exact_mod_cast he)]

theorem root_bounds {M : K4 G} (hB : M.Radius B)
    (strict : StrictTable (table M.color δ ε))
    (fits : Fits G (table M.color δ ε) K p) (hK : 0 ≤ K) (cap : K ≤ 2)
    (he : 0 ≤ ε) (budget : (B : ℝ)*ε ≤ δ) (i j : Color) (ne : i ≠ j) :
    (cost δ ε i j : ℝ) - 4*δ ≤ ‖p (M.root i)-p (M.root j)‖ ∧
    ‖p (M.root i)-p (M.root j)‖ ≤ K * (cost δ ε i j : ℝ) + 4*δ := by
  obtain ⟨x,y,n,m,a,b,c,d,e⟩ := hB i j ne
  have left := (a.bound strict fits hK he).trans (radius_le hK cap he budget d)
  have right := (b.bound strict fits hK he).trans (radius_le hK cap he budget e)
  have xi := a.same.symm.trans (M.own i)
  have yj := b.same.symm.trans (M.own j)
  have xy : x ≠ y := fun h => ne (xi.symm.trans ((congrArg M.color h).trans yj))
  have length : table M.color δ ε x y = cost δ ε i j := by
    rw [table,if_neg xy,xi,yj]
  obtain ⟨lo,hi⟩ := fits.edge strict c
  rw [length] at lo hi
  constructor
  · rw [norm_sub_rev] at left
    linarith [triangle (p x) (p (M.root i)) (p y),
      triangle (p (M.root i)) (p (M.root j)) (p y)]
  rw [norm_sub_rev] at right
  linarith [triangle (p (M.root i)) (p x) (p (M.root j)),triangle (p x) (p y) (p (M.root j))]

assert_kernel_only Fits.edge
assert_kernel_only Walk.bound
assert_kernel_only root_bounds

end TetraStereo.Combinatorics.Universal.Hinge.Minor
