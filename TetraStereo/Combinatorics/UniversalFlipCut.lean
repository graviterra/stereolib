import Mathlib.Analysis.InnerProductSpace.Basic
import TetraStereo.KernelOnly

/-!
# Exact cut tests for boxes of squared distances

The form uses ordered pairs, giving twice the squared norm on balanced
weights. A minimizing corner for any fixed weight vector is determined
by its signs. Every nonzero balanced vector has both signs, so only
nontrivial bipartitions matter. Complementary bit vectors give exactly
the same corner. No symmetry or positivity of the endpoints is needed
for the box theorem.
-/

namespace TetraStereo.Combinatorics.Universal.Flip

variable {I : Type*}

def Box (lo hi s : I → I → ℝ) : Prop :=
  ∀ i j, lo i j ≤ s i j ∧ s i j ≤ hi i j

def cut (lo hi : I → I → ℝ) (c : I → Bool) (i j : I) : ℝ :=
  if c i = c j then hi i j else lo i j

def Split (c : I → Bool) : Prop := ∃ i j, c i ≠ c j

theorem cut_box (lo hi : I → I → ℝ) (ord : ∀ i j, lo i j ≤ hi i j) (c : I → Bool) :
    Box lo hi (cut lo hi c) := by
  intro i j
  unfold cut
  split <;> simp [ord]

theorem cut_compl (lo hi : I → I → ℝ) (c : I → Bool) :
    cut lo hi (fun i => !(c i)) = cut lo hi c := by
  funext i j
  simp [cut]

noncomputable def side (v : I → ℝ) (i : I) : Bool := decide (0 < v i)

variable [Fintype I]

noncomputable def form (s : I → I → ℝ) (v : I → ℝ) : ℝ :=
  -∑ i, ∑ j, v i * v j * s i j

def PD (s : I → I → ℝ) : Prop :=
  ∀ v : I → ℝ, ∑ i, v i = 0 → v ≠ 0 → 0 < form s v

def PSD (s : I → I → ℝ) : Prop :=
  ∀ v : I → ℝ, ∑ i, v i = 0 → 0 ≤ form s v

theorem side_split {v : I → ℝ} (h : ∑ i, v i = 0) (ne : v ≠ 0) : Split (side v) := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  change v k ≠ 0 at hk
  obtain ⟨i,_,hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero v h
    ⟨k,Finset.mem_univ _,hk⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero (fun i => -v i)
    (show ∑ i, -v i = 0 by rw [Finset.sum_neg_distrib,h,neg_zero])
    ⟨k,Finset.mem_univ _,neg_ne_zero.mpr hk⟩
  have hn : ¬ 0 < v j := not_lt.mpr (neg_pos.mp hj).le
  exact ⟨i,j,by simp [side,hi,hn]⟩

/-- Exact minimum on the complete box for this particular vector. -/
theorem form_cut_le {lo hi s : I → I → ℝ} (hs : Box lo hi s) (v : I → ℝ) :
    form (cut lo hi (side v)) v ≤ form s v := by
  apply neg_le_neg
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨a,b⟩ := hs i j
  by_cases u : 0 < v i <;> by_cases w : 0 < v j <;> simp only [cut,side,
    u,w,decide_true,decide_false,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
  · exact mul_le_mul_of_nonneg_left b (mul_nonneg u.le w.le)
  · exact mul_le_mul_of_nonpos_left a (mul_nonpos_of_nonneg_of_nonpos u.le (le_of_not_gt w))
  · exact mul_le_mul_of_nonpos_left a (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt u) w.le)
  exact mul_le_mul_of_nonneg_left b (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt u) (le_of_not_gt w))

theorem cut_iff (lo hi : I → I → ℝ) (ord : ∀ i j, lo i j ≤ hi i j) :
    (∀ c, Split c → PD (cut lo hi c)) ↔ ∀ s, Box lo hi s → PD s := by
  constructor
  · intro test s hs v h ne
    exact (test _ (side_split h ne) v h ne).trans_le (form_cut_le hs v)
  exact fun test c _ => test _ (cut_box lo hi ord c)

theorem cut_iff_weak (lo hi : I → I → ℝ) (ord : ∀ i j, lo i j ≤ hi i j) :
    (∀ c, Split c → PSD (cut lo hi c)) ↔ ∀ s, Box lo hi s → PSD s := by
  constructor
  · intro test s hs v h
    by_cases ne : v = 0
    · simp [ne,form]
    exact (test _ (side_split h ne) v h).trans (form_cut_le hs v)
  exact fun test c _ => test _ (cut_box lo hi ord c)

/-- Pinning one bit to false discards the duplicate complement of
each split. With four indices exactly seven tests remain. -/
theorem cut_iff_at (lo hi : I → I → ℝ) (ord : ∀ i j, lo i j ≤ hi i j) (a : I) :
    (∀ c, c a = false → Split c → PD (cut lo hi c)) ↔ ∀ s, Box lo hi s → PD s := by
  rw [← cut_iff lo hi ord]
  constructor
  · intro test c hc
    cases h : c a with
    | false => exact test c h hc
    | true =>
      rw [← cut_compl]
      obtain ⟨i,j,ne⟩ := hc
      exact test _ (by simp [h]) ⟨i,j,by simpa⟩
  exact fun test c _ => test c

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem form_sq_dist (x : I → E) (v : I → ℝ) (h : ∑ i, v i = 0) :
    form (fun i j => ‖x i - x j‖^2) v = 2 * ‖∑ i, v i • x i‖^2 := by
  have eq := inner_sum_smul_sum_smul_of_sum_eq_zero x h x h
  rw [real_inner_self_eq_norm_sq] at eq
  rw [eq,form]
  simp only [sq]
  ring

theorem psd_sq_dist (x : I → E) : PSD (fun i j => ‖x i - x j‖^2) := by
  intro v h
  rw [form_sq_dist x v h]
  positivity

theorem cut_obstruction (lo hi : I → I → ℝ) (x : I → E) (v : I → ℝ)
    (hx : Box lo hi (fun i j => ‖x i - x j‖^2)) (hz : ∑ i, v i = 0)
    (ne : v ≠ 0) (flat : ∑ i, v i • x i = 0) :
    Split (side v) ∧ form (cut lo hi (side v)) v ≤ 0 := by
  have le := form_cut_le hx v
  rw [form_sq_dist x v hz,flat,norm_zero] at le
  exact ⟨side_split hz ne,by simpa using le⟩

assert_kernel_only cut_iff
assert_kernel_only cut_iff_weak
assert_kernel_only cut_iff_at
assert_kernel_only form_sq_dist
assert_kernel_only cut_obstruction

end TetraStereo.Combinatorics.Universal.Flip
