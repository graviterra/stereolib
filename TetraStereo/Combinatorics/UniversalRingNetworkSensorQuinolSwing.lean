import TetraStereo.Combinatorics.UniversalRingNetworkQuinolGeometry
import TetraStereo.Combinatorics.UniversalRingNetworkLeaf

/-!
# Inward motion of both hydroxyl hydrogens at fixed bond lengths

Reduce the two absolute axial coordinates by t and increase the heights
so that both O–H distances remain 96. Each of the four active squared
distances then decreases by exactly 418 t. A final arbitrarily small
motion of one aromatic H can remove every nonidentity permutation
without changing any of those four readings. Bond angles may vary.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set Recover Flex Role
noncomputable section

private def height (t : ℝ) := √(96^2 - (32-t)^2)

private def swingPose (t : ℝ) (i : Site) : V :=
  if i.2 = tail then !₂[(signZ i.1 : ℝ)*(311-t),0,height t] else refPose i

private theorem swing_start : swingPose 0 = refPose := by
  have z : height 0 = 64 * √2 := by
    unfold height
    rw [show (96:ℝ)^2 - (32-0)^2 = (64 * √2)^2 by norm_num [mul_pow],
      Real.sqrt_sq (by positivity)]
  funext i
  by_cases a : i.2 = tail
  · obtain ⟨s,k⟩ := i
    change k = tail at a
    subst k
    simp [swingPose,refPose,pose,offset,axis,along,across,z]
  simp only [swingPose,if_neg a]

private theorem swing_limit : Tendsto swingPose (𝓝[>] 0) (𝓝 refPose) := by
  have c : Continuous swingPose := by
    apply continuous_pi
    intro i
    by_cases a : i.2 = tail
    · simp only [swingPose,if_pos a]
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro k
      fin_cases k <;> simp [Matrix.cons_val_two,height] <;> fun_prop
    simp only [swingPose,if_neg a]
    exact continuous_const
  simpa only [swing_start] using
    (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private theorem swing_lock {t : ℝ} (z : (height t)^2 = 96^2 - (32-t)^2) :
    Locked Bond refPose (swingPose t) := by
  have radial (s : Bool) : table (swingPose t) ((s,tail),(s,oxy)) = 9216 := by
    cases s <;>
      norm_num [table,sq3,swingPose,refPose,pose,axis,signZ,along,across,offset,
        show oxy ≠ tail by decide,Matrix.cons_val_two] <;> linarith only [z]
  have on : ∀ i j : Site, Bond i j →
      (i.2 ≠ tail ∧ j.2 ≠ tail) ∨
      (i.2 = tail ∧ j = (i.1,oxy)) ∨ (j.2 = tail ∧ i = (j.1,oxy)) := by decide
  have ht (i : Site) (hi : i.2 = tail) :
      table (swingPose t) (i,(i.1,oxy)) = table refPose (i,(i.1,oxy)) := by
    obtain ⟨s,k⟩ := i
    change k = tail at hi
    subst k
    exact (radial s).trans (lengths ref_circle s).1.symm
  intro i j e
  rcases on i j e with ⟨a,b⟩|⟨a,rfl⟩|⟨b,rfl⟩
  · simp only [table,swingPose,if_neg a,if_neg b]
  · exact ht i a
  simpa only [table,norm_sub_rev (swingPose t j) (swingPose t (j.1,oxy)),
    norm_sub_rev (refPose j) (refPose (j.1,oxy))] using ht j b

private theorem change_sq {t : ℝ} (z : (height t)^2 = 96^2 - (32-t)^2) (s b : Bool) :
    table (swingPose t) ((s,tail),(s,flank b)) = 80973 - 418*t := by
  cases s <;> cases b <;>
    norm_num [table,sq3,swingPose,refPose,pose,axis,signZ,along,across,offset,
      show flank true ≠ tail by decide, show flank false ≠ tail by decide,Matrix.cons_val_two] <;>
    linarith only [z,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

/-- The four limiting contacts can be made strictly shorter in one
asymmetric realization arbitrarily close to the vertical reference. -/
theorem inward_swing :
    ∃ᶠ q in 𝓝 refPose, Locked Bond refPose q ∧ Function.Injective q ∧ free (table q) ∧
      ∀ s b, table q ((s,tail),(s,flank b)) < 80973 := by
  rw [frequently_iff]
  intro U hu
  obtain ⟨W,sub,op,inW⟩ := mem_nhds_iff.mp hu
  have inj : Function.Injective refPose := pose_injective _ _
  have region : ∀ᶠ t in 𝓝[>] (0:ℝ), swingPose t ∈ W ∧ Function.Injective (swingPose t) :=
    swing_limit.eventually ((show ∀ᶠ q in 𝓝 refPose, q ∈ W from op.mem_nhds inW).and
      (keep_injective inj))
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ t in 𝓝 (0:ℝ), t < 1).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,⟨w,k⟩,a,b⟩ := (region.and (pos.and small)).exists
  have z : (height t)^2 = 96^2 - (32-t)^2 := by
    exact Real.sq_sqrt (by nlinarith)
  have leaf : Leaf Bond (true,ringH true) (true,flank true) := by unfold Leaf; decide
  have near : ∀ᶠ q in 𝓝 (swingPose t), q ∈ W := op.mem_nhds w
  obtain ⟨q,⟨stay,l,iq,_,fq⟩,inside⟩ :=
    ((leaf.separate_one (by decide) k).and_eventually near).exists
  refine ⟨q,sub inside,fun i j e => (l i j e).trans (swing_lock z i j e),iq,fq,?_⟩
  intro s d
  have avoid : ∀ x y, (x,tail) ≠ (true,ringH true) ∧ (x,flank y) ≠ (true,ringH true) := by
    decide
  have eq : table q ((s,tail),(s,flank d)) =
      table (swingPose t) ((s,tail),(s,flank d)) := by
    simp only [table,stay _ (avoid s d).1,stay _ (avoid s d).2]
  rw [eq,change_sq z]
  linarith only [a]

assert_kernel_only inward_swing
end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
