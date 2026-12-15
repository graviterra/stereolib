import TetraStereo.Combinatorics.UniversalPackingOpposed
import TetraStereo.Combinatorics.UniversalHingeClearance

/-!
# A three-bond distance forced by the surrounding shell

The point shared by the two central sites may have any direction. A
single dependence between the triples supplies two bounds at that
same point. There is no assumption on any other pair of bridges.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Hinge Hinge.Gap

theorem far_mean {p : Fin 3 → V} {i : Fin 3} {y M : V} {w : Fin 3 → ℝ} {l u t : ℝ}
    (hw : ∀ j, 0 ≤ w j) (sw : ∑ j, w j = 1) (wi : w i = 0)
    (dist : ∀ j, ‖p j-y‖^2 ∈ Set.Icc l u) (at_i : ‖p i-M‖ = 1)
    (far : ∀ j, j ≠ i → t ≤ ‖p j-M‖^2) :
    t-1-(u-l) ≤ 2*⟪y-M,(∑ j, w j • p j)-p i⟫_ℝ := by
  have each (j : Fin 3) : w j * (t-1-(u-l)) ≤
      2 * ⟪y-M,w j • (p j-p i)⟫_ℝ := by
    by_cases e : j=i
    · simp [e,wi]
    have d (k : Fin 3) : ‖p k-y‖^2 = ‖p k-M‖^2 - 2*⟪y-M,p k-M⟫_ℝ + ‖y-M‖^2 := by
      have h := norm_sub_sq_real (y-M) (p k-M)
      rw [sub_sub_sub_cancel_right,norm_sub_rev y (p k)] at h
      linarith only [h]
    have g : t-1-(u-l) ≤ 2*⟪y-M,p j-p i⟫_ℝ := by
      rw [← sub_sub_sub_cancel_right (p j) (p i) M,inner_sub_right]
      have hi := d i
      rw [at_i] at hi
      linarith only [hi,d j,(dist i).1,(dist j).2,far j e]
    rw [real_inner_smul_right,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left g (hw j)
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  rw [← Finset.sum_mul,sw,one_mul,← Finset.mul_sum,← inner_sum] at h
  simpa only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sw,one_smul] using h

theorem depth (p q : Fin 3 → V) (M : Fin 3 → Fin 3 → V) {l u c t : ℝ}
    (hc : 0 ≤ c) (gap : u-l < c^2)
    (bounds : ∀ i j, ‖p i-q j‖^2 ∈ Set.Icc l u)
    (sepP : ∀ i j, i ≠ j → c ≤ ‖p i-p j‖)
    (sepQ : ∀ i j, i ≠ j → c ≤ ‖q i-q j‖)
    (left : ∀ i j, ‖p i-M i j‖ = 1) (right : ∀ i j, ‖q j-M i j‖ = 1)
    (fp : ∀ i j k, k ≠ i → t ≤ ‖p k-M i j‖^2)
    (fq : ∀ i j k, k ≠ j → t ≤ ‖q k-M i j‖^2) :
    t ≤ 1 + (u-l) + u/8 := by
  have hu := (sq_nonneg _).trans (bounds 0 0).2
  obtain ⟨a,b,az,bz,same,an,bn⟩ := crossing_active p q l u c (Real.sqrt u)
    hc (Real.sqrt_nonneg _) (Real.sq_sqrt hu).symm.le bounds sepP sepQ gap
  obtain ⟨i,m,w,_,hw,sw,wi,_,_,px,g⟩ := triangle_pole p a az an
  obtain ⟨j,n,z,hn,hz,sz,zj,_,_,qy,k⟩ := triangle_pole q b bz bn
  let A := (∑ r, w r • p r)-p i
  let B := (∑ r, z r • q r)-q j
  rw [px,qy] at same
  have dep : n • B = m • A := by
    unfold A B
    rw [← neg_sub (p i),← neg_sub (q j),smul_neg,smul_neg,same]
  have rev (s r) : ‖q r-p s‖^2 ∈ Set.Icc l u := by rw [norm_sub_rev]; exact bounds s r
  have x : 0 < ⟪q j-p i,A⟫_ℝ := by
    unfold A
    linarith only [gap,g (q j) l u c hc (fun r => bounds r j) sepP]
  have y : 0 < ⟪p i-q j,B⟫_ℝ := by
    unfold B
    linarith only [gap,k (p i) l u c hc (rev i) sepQ]
  have ax := averaged (M i j) A hz sz (fun r =>
    far_mean hw sw wi (fun s => bounds s r) (left i j) (fp i j))
  have ay := averaged (M i j) B hw sw (fun r =>
    far_mean hz sz zj (rev r) (right i j) (fq i j))
  have h := opposed_bound (X:=p i) (Y:=q j) (M:=M i j) (K:=t-1-(u-l)) x y
    (opposing (X:=p i) (Y:=q j) hn dep x y)
    (by rw [show q j-M i j+B = (∑ r, z r • q r)-M i j by unfold B; abel]; exact ax)
    (by rw [show p i-M i j+A = (∑ r, w r • p r)-M i j by unfold A; abel]; exact ay)
  linarith only [h,(rev i j).2]

assert_kernel_only far_mean
assert_kernel_only depth
end
end TetraStereo.Combinatorics.Universal.Packing
