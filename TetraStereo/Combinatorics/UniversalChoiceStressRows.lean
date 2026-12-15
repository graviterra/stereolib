import TetraStereo.Combinatorics.UniversalChoiceStress

/-!
# From exact bond and chord distances to site reconstruction

Both inputs contain squared distances. A bond contributes the total
chord-to-bond ratio and each chord contributes −1. The resulting signed
sum vanishes on every common placement. A normalized certificate row
then reconstructs its pivot from the other sites.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Stress

open scoped InnerProductSpace

variable {I E J : Type} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {B C : Type} [Fintype B] [Fintype C]

def weights (b : B → ℚ) (c : C → ℚ) : B ⊕ C → ℚ :=
  Sum.elim (fun _ => (∑ k, c k) / ∑ j, b j) (fun _ => -1)

def Reads (edges : E → I × I) (q : E → ℚ) (p : I → V) :=
  ∀ e, ‖p (edges e).1 - p (edges e).2‖^2 = (q e:ℝ)

variable {bs : B → I × I} {cs : C → I × I} {b : B → ℚ} {c : C → ℚ} {p : I → V}

omit [InnerProductSpace ℝ V] in
theorem calibrated (hb : Reads bs b p) (hc : Reads cs c p) (nonzero : ∑ j, b j ≠ 0) :
    total (weights b c) (Sum.elim bs cs) p = 0 := by
  unfold Reads at hb hc
  have hn : (∑ j, (b j:ℝ)) ≠ 0 := by exact_mod_cast nonzero
  simp only [total,Fintype.sum_sum_type,weights,Sum.elim_inl,Sum.elim_inr,hb,hc]
  push_cast
  simp only [neg_one_mul,Finset.sum_neg_distrib,← Finset.mul_sum,div_mul_cancel₀ _ hn,
    add_neg_cancel]

variable [Fintype I] [DecidableEq I] [Fintype J] {d : J → ℚ} {u : J → I → ℚ}

theorem rows_forced (h : check (weights b c) (Sum.elim bs cs) d u = true)
    (hb : Reads bs b p) (hc : Reads cs c p) (nonzero : ∑ j, b j ≠ 0) (j : J) :
    read (u j) p = 0 :=
  forced h (calibrated hb hc nonzero).le j

def pivotRow (i : I) (r : I → ℚ) (k : I) : ℚ :=
  (if i = k then 1 else 0) - r k

theorem read_pivot (i : I) (r : I → ℚ) (p : I → V) :
    read (pivotRow i r) p = p i - read r p := by
  simp [read,pivotRow,sub_smul,Finset.sum_sub_distrib,apply_ite (fun q : ℚ => (q:ℝ)),ite_smul]

theorem reconstruct (h : check (weights b c) (Sum.elim bs cs) d u = true)
    (hb : Reads bs b p) (hc : Reads cs c p) (nonzero : ∑ j, b j ≠ 0)
    {i : I} {r : I → ℚ} (j : J) (row : u j = pivotRow i r) :
    p i = read r p := by
  have e := rows_forced h hb hc nonzero j
  rw [row,read_pivot] at e
  exact sub_eq_zero.mp e

assert_kernel_only calibrated
assert_kernel_only rows_forced
assert_kernel_only read_pivot
assert_kernel_only reconstruct

end TetraStereo.Combinatorics.Universal.Choice.Stress
