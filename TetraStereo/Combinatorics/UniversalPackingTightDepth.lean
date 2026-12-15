import TetraStereo.Combinatorics.UniversalPackingTight

/-!
# Interpolating central and outer estimates on a cage

Apply both means at the same pole of each triple. The weighted inequality
uses only the lower endpoint of the central span interval once the
coefficient r(1-r) is at least one eighth.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Hinge Hinge.Gap

theorem tight_depth (p q : Fin 3 → V) (M : Fin 3 → Fin 3 → V) {l u c t r : ℝ}
    (pr : 0 < r) (lr : r ≤ 1) (hr : 1/8 ≤ r*(1-r))
    (hc : 0 ≤ c) (gap : u-l < c^2)
    (bounds : ∀ i j, ‖p i-q j‖^2 ∈ Set.Icc l u)
    (sepP : ∀ i j, i ≠ j → c ≤ ‖p i-p j‖)
    (sepQ : ∀ i j, i ≠ j → c ≤ ‖q i-q j‖)
    (left : ∀ i j, ‖p i-M i j‖ = 1) (right : ∀ i j, ‖q j-M i j‖ = 1)
    (fp : ∀ i j k, k ≠ i → t+(‖p k-q j‖^2-l) ≤ ‖p k-M i j‖^2)
    (fq : ∀ i j k, k ≠ j → t+(‖q k-p i‖^2-l) ≤ ‖q k-M i j‖^2) :
    r*(t-1) ≤ r^2*(u-l)+l/8 := by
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
    far_mean hw sw wi (fun s => bounds s r) (left i j) (fun s ne =>
      le_trans (le_add_of_nonneg_right (sub_nonneg.mpr (bounds s j).1)) (fp i j s ne)))
  have ay := averaged (M i j) B hw sw (fun r =>
    far_mean hz sz zj (rev r) (right i j) (fun s ne =>
      le_trans (le_add_of_nonneg_right (sub_nonneg.mpr (rev i s).1)) (fq i j s ne)))
  have px' := center_mean hw sw wi (left i j) (fp i j)
  have qy' := center_mean hz sz zj (right i j) (fq i j)
  rw [norm_sub_rev (p i) (q j)] at px'
  exact tight_opposed (X:=p i) (Y:=q j) (M:=M i j) pr lr hr (rev i j).1 x y
    (opposing (X:=p i) (Y:=q j) hn dep x y)
    (by unfold A; linarith only [px']) (by unfold B; linarith only [qy'])
    (by rw [show q j-M i j+B = (∑ r, z r • q r)-M i j by unfold B; abel]; exact ax)
    (by rw [show p i-M i j+A = (∑ r, w r • p r)-M i j by unfold A; abel]; exact ay)

variable {P Q : Fin 3 → V} {M : Fin 3 → Fin 3 → V} {δ r : ℝ}

theorem Cage.tight (h : Cage P Q M δ δ) (hw : δ < 1/4)
    (pr : 0 < r) (lr : r ≤ 1) (hr : 1/8 ≤ r*(1-r)) :
    r*((5/3-2*δ)^2-1) ≤ r^2*(4*δ)+(8/3-2*δ)/8 := by
  have hc : 0 ≤ 1/3-δ := by linarith
  have fp (i j k : Fin 3) (hk : k ≠ i) :
      (5/3-2*δ)^2+(‖P k-Q j‖^2-(8/3-2*δ)) ≤ ‖P k-M i j‖^2 := by
    have f := span_excess hc (h.left k j) (h.right k j)
      (by linarith only [(h.span k j).1]) (m:=M i j)
      (by linarith only [h.bendQ i j k hk])
    linarith only [f]
  have fq (i j k : Fin 3) (hk : k ≠ j) :
      (5/3-2*δ)^2+(‖Q k-P i‖^2-(8/3-2*δ)) ≤ ‖Q k-M i j‖^2 := by
    have f := span_excess hc (h.right i k) (h.left i k)
      (by rw [norm_sub_rev];linarith only [(h.span i k).1]) (m:=M i j)
      (by linarith only [h.bendP i j k hk])
    linarith only [f]
  have e := tight_depth P Q M pr lr hr (c:=1) (by norm_num) (by linarith) h.span
    h.clearP h.clearQ h.left h.right fp fq
  linarith only [e]

assert_kernel_only tight_depth
assert_kernel_only Cage.tight
end
end TetraStereo.Combinatorics.Universal.Packing
