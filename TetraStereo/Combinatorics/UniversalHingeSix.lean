import TetraStereo.Combinatorics.UniversalHingeClearance
import TetraStereo.Combinatorics.UniversalHingeOpposite

/-!
# Sharp clearance of two triples whose nine cross distances lie in a shell

For squared width h² with 2h ≤ R, the smaller of the two within-part
minima is at most sqrt(2Rh−h²). The height argument uses no lower bound on
cross distances other than the specified inner shell. If clearance
also applies across triples, it supplies a second upper bound.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

namespace Gap

private theorem product {P Q : V} {m n h : ℝ} (hm : m ≠ 0) (hn : n ≠ 0)
    (same : m • P = n • Q)
    (energy : 4*‖m • P‖^2 ≤ h^2*(2*|m|)*(2*|n|)) : ‖P‖*‖Q‖ ≤ h^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*|m| * |n| by positivity)
  have z : ‖m • P‖ = ‖n • Q‖ := congrArg norm same
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at z
  rw [norm_smul,Real.norm_eq_abs,sq (|m| * ‖P‖)] at energy
  nth_rw 2 [z] at energy
  linarith only [energy]

theorem shell (p q : Fin 3 → V) (R h c : ℝ) (hc : 0 ≤ c) (hp : 0 ≤ h)
    (cap : 2*h ≤ R) (bounds : ∀ i j, ‖p i-q j‖^2 ∈ Set.Icc (R^2-h^2) (R^2))
    (sepP : ∀ i j, i ≠ j → c ≤ ‖p i-p j‖)
    (sepQ : ∀ i j, i ≠ j → c ≤ ‖q i-q j‖) :
    c^2 ≤ 2*R*h-h^2 := by
  by_cases easy : c^2 ≤ h^2
  · nlinarith
  have gap : R^2-(R^2-h^2) < c^2 := by linarith
  obtain ⟨a,b,az,bz,same,an,bn⟩ := crossing_active p q _ _ c R hc (by linarith)
    le_rfl bounds sepP sepQ gap
  have en := mixed_energy p q _ _ bounds a b az bz same
  obtain ⟨i,m,w,hm,hw,sw,_,am,_,px,g⟩ := triangle_pole p a az an
  obtain ⟨j,n,z,hn,hz,sz,_,bnorm,_,qy,k⟩ := triangle_pole q b bz bn
  let A := (∑ t, w t • p t)-p i
  let B := (∑ t, z t • q t)-q j
  rw [px,qy] at same
  rw [px,am,bnorm,show R^2-(R^2-h^2) = h^2 from by ring] at en
  have prod : ‖A‖*‖B‖ ≤ h^2 := by
    unfold A B
    rw [norm_sub_rev _ (p i),norm_sub_rev _ (q j)]
    exact product hm hn same en
  have dep : n • B = m • A := by
    unfold A B
    rw [← neg_sub (p i),← neg_sub (q j),smul_neg,smul_neg,same]
  have gx (t) : c^2-h^2 ≤ 2*⟪q t-p i,A⟫_ℝ := by
    simpa only [show R^2-(R^2-h^2) = h^2 from by ring] using g (q t) _ _ c hc (fun s => bounds s t) sepP
  have ky (t) : c^2-h^2 ≤ 2*⟪p t-q j,B⟫_ℝ := by
    have k0 := k (p t) (R^2-h^2) (R^2) c hc
      (fun s => by rw [norm_sub_rev]; exact bounds t s) sepQ
    exact le_trans (by linarith only) k0
  have ax := averaged (p i) A hz sz gx
  have ay := averaged (q j) B hw sw ky
  have dist : ‖p i-q j‖ ≤ R := by nlinarith [(bounds i j).2]
  have t := heights (X:=p i) (Y:=q j) (D:=c^2-h^2) hn (by linarith) cap hp dist dep prod
    (gx j) (ky i) (by rw [show q j-p i+B = (∑ t, z t • q t)-p i from by unfold B; abel]; exact ax)
    (by rw [show p i-q j+A = (∑ t, w t • p t)-q j from by unfold A; abel]; exact ay)
  linarith

theorem global (p q : Fin 3 → V) (R c : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ R)
    (bounds : ∀ i j, ‖p i-q j‖^2 ∈ Set.Icc (c^2) (R^2))
    (sepP : ∀ i j, i ≠ j → c ≤ ‖p i-p j‖)
    (sepQ : ∀ i j, i ≠ j → c ≤ ‖q i-q j‖) :
    c^2 ≤ 3*R^2/4 := by
  by_contra! bad
  have t := shell p q R (R/2) c hc (by positivity) (by linarith)
    (fun i j => ⟨by linarith [(bounds i j).1],(bounds i j).2⟩) sepP sepQ
  linarith

assert_kernel_only shell
assert_kernel_only global
end Gap
end
end TetraStereo.Combinatorics.Universal.Hinge
