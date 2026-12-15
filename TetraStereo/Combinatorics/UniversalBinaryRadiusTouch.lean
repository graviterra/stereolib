import TetraStereo.Combinatorics.UniversalBinaryRadiusBase
import TetraStereo.Combinatorics.UniversalBinaryCircuit

/-!
# At minimum displacement the entire potential failure is local

All participating neighbors have forced displacements at the threshold.
The center is free only when the weights sum to zero.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime UniversalStereo HexagonStrip
open Packing
open scoped InnerProductSpace
namespace Radius
noncomputable section
variable {I : Type} [Fintype I] {G : Net I} {p q : I → V} {i : I} {w : I → ℝ} {r : ℝ}

def side (p : I → V) (i : I) (w : I → ℝ) (r : ℝ) : Prop :=
  ∃ (c d : V), ‖c‖ ≤ r ∧
    (∑ j, w j) • c = |∑ j, w j| • offset p i w ∧
    ∀ j, w j ≠ 0 → ⟪d,(p j - aim (w j) (offset p i w)) - (p i+c)⟫_ℝ < 0

def Margin (G : Net I) (p : I → V) (r : ℝ) :=
  ∀ i w, Sparse G i w → r ≤ ‖offset p i w‖

def Safe (G : Net I) (p : I → V) (r : ℝ) :=
  ∀ i w, Sparse G i w →
    r ≤ ‖offset p i w‖ ∧ (r = ‖offset p i w‖ → ¬ side p i w r)

theorem Sparse.loss_sum (h : Sparse G i w) (p q : I → V)
    (dep : (∑ j, w j • (q j-q i)) = 0) :
    (∑ j, loss (w j) (p j-q j) (offset p i w)) +
      loss (∑ j, w j) (q i-p i) (offset p i w) = 0 := by
  have s : (∑ j, w j • (p j-q j)) + (∑ j, w j) • (q i-p i) =
      scale w • offset p i w := by
    rw [← h.balance]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at dep ⊢
    rw [sub_eq_zero.mp dep]
    abel
  simp only [loss, Finset.sum_sub_distrib, ← inner_sum, ← Finset.sum_mul]
  rw [sub_add_sub_comm, ← inner_add_right,s,real_inner_smul_right,
    real_inner_self_eq_norm_sq,← add_mul]
  exact sub_self _

theorem Sparse.touch (h : Sparse G i w) (mv : ∀ j, ‖q j-p j‖ ≤ r)
    (dep : (∑ j, w j • (q j-q i)) = 0) {d : V}
    (orient : ∀ j, w j ≠ 0 → ⟪d,q j-q i⟫_ℝ < 0) (lo : r ≤ ‖offset p i w‖) :
    r = ‖offset p i w‖ ∧ side p i w r := by
  let t := offset p i w
  have z := h.loss_sum p q dep
  have b (j : I) : ‖p j-q j‖ ≤ ‖t‖ := by rw [norm_sub_rev]; exact (mv j).trans lo
  have hp (j : I) (_ : j ∈ Finset.univ) := loss_nonneg (w j) (b j)
  have pair := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hp)
    (loss_nonneg (∑ j, w j) ((mv i).trans lo))).mp z
  have frozen (j : I) (n : w j ≠ 0) : p j-q j = aim (w j) t :=
    loss_zero (b j) ((Finset.sum_eq_zero_iff_of_nonneg hp).mp pair.1 j (Finset.mem_univ j)) n
  obtain ⟨k,hk⟩ := h.2.2.1
  have bd := mv k
  rw [norm_sub_rev,frozen k hk.ne',aim_norm] at bd
  refine ⟨le_antisymm lo bd,q i-p i,d,mv i,?_,?_⟩
  · by_cases s : (∑ j, w j) = 0
    · simp [s]
    rw [loss_zero ((mv i).trans lo) pair.2 s,aim_smul]
  intro j n
  change ⟪d,(p j - aim (w j) t) - (p i+(q i-p i))⟫_ℝ < 0
  rw [← frozen j n,sub_sub_cancel,add_sub_cancel]
  exact orient j n

theorem Margin.free_open (h : Margin G p r) (mv : ∀ j, ‖q j-p j‖ < r) :
    G.FreeStars q := by
  by_contra bad
  obtain ⟨i,w,s,d,b,on,pos,neg,dep⟩ := small_side bad
  have m : Sparse G i w :=
    ⟨⟨s,b,fun j n => (on j n).1⟩,fun j n => (on j n).2.1,pos,neg⟩
  obtain ⟨k,hk⟩ := pos
  have lo := h i w m
  have strict : 0 < loss (w k) (p k-q k) (offset p i w) := by
    have a : ‖p k-q k‖ < ‖offset p i w‖ := by rw [norm_sub_rev]; exact (mv k).trans_le lo
    exact lt_of_le_of_ne (loss_nonneg _ a.le) fun z => by
      rw [loss_zero a.le z.symm hk.ne',aim_norm] at a
      exact (lt_irrefl _) a
  have all (j : I) (_ : j ∈ Finset.univ) :=
    loss_nonneg (w j) (show ‖p j-q j‖ ≤ ‖offset p i w‖ by
      rw [norm_sub_rev]; exact (mv j).le.trans lo)
  exact (add_pos_of_pos_of_nonneg (Finset.sum_pos' all ⟨k,Finset.mem_univ k,strict⟩)
    (loss_nonneg (∑ j, w j) ((mv i).le.trans lo))).ne' (m.loss_sum p q dep)

theorem Safe.free (h : Safe G p r) (mv : ∀ j, ‖q j-p j‖ ≤ r) :
    G.FreeStars q := by
  by_contra bad
  obtain ⟨i,w,s,d,b,on,pos,neg,dep⟩ := small_side bad
  have m : Sparse G i w :=
    ⟨⟨s,b,fun j n => (on j n).1⟩,fun j n => (on j n).2.1,pos,neg⟩
  obtain ⟨lo,a⟩ := h i w m
  obtain ⟨e,side⟩ := m.touch mv dep (d:=d) (fun j n => (on j n).2.2) lo
  exact a e side

assert_kernel_only Sparse.touch
assert_kernel_only Margin.free_open
assert_kernel_only Safe.free
end
end Radius
end TetraStereo.Combinatorics.Universal.Binary
