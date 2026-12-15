import TetraStereo.Combinatorics.UniversalHingeCircleMove
import TetraStereo.Combinatorics.UniversalHingePose

/-!
# Local corrections for one or two prescribed squared distances

A trial position and its earlier neighbours may all move. Radial normalization
fixes a single length. For two lengths the nearest radial direction on the
intersection circle varies continuously near a noncollinear solution.
-/

namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip Hinge Filter Topology
open scoped InnerProductSpace
noncomputable section

/-- Correct a trial site to a sphere about the supplied anchor. -/
def mono (r : ℝ) (x a : V) : V :=
  a + Real.sqrt r • (‖x-a‖⁻¹ • (x-a))

theorem mono_spec {r : ℝ} {x a : V} (ha : ‖x-a‖^2 = r) (reg : x ≠ a) :
    mono r x a = x ∧ ContinuousAt (fun z : V × V => mono r z.1 z.2) (x,a) ∧
    ∀ᶠ z : V × V in 𝓝 (x,a), ‖mono r z.1 z.2 - z.2‖^2 = r := by
  have nz : x-a ≠ 0 := sub_ne_zero.mpr reg
  have len : Real.sqrt r = ‖x-a‖ := by rw [← ha,Real.sqrt_sq (norm_nonneg _)]
  have c : ContinuousAt (fun z : V × V => z.1-z.2) (x,a) := by fun_prop
  refine ⟨?_,?_,?_⟩
  · rw [mono,len,smul_inv_smul₀ (norm_ne_zero_iff.mpr nz),add_sub_cancel]
  · have unit := (c.norm.inv₀ (norm_ne_zero_iff.mpr nz)).smul c
    exact continuousAt_snd.add (continuousAt_const.smul unit)
  filter_upwards [c.eventually_ne nz] with z hz
  have unit : ‖‖z.1-z.2‖⁻¹ • (z.1-z.2)‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  rw [mono,add_sub_cancel_left,norm_smul,unit,mul_one,len,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),ha]

/-- Correct a trial site to the simultaneous intersection of two spheres. -/
def duo (r s : ℝ) (x a b : V) : V :=
  move x a b (Real.sqrt r) (Real.sqrt s) (a,b)

theorem duo_spec {r s : ℝ} {x a b : V} (ha : ‖x-a‖^2 = r) (hb : ‖x-b‖^2 = s)
    (reg : cp (b-a) (x-a) ≠ 0) :
    duo r s x a b = x ∧
    ContinuousAt (fun z : V × V × V => duo r s z.1 z.2.1 z.2.2) (x,a,b) ∧
    ∀ᶠ z : V × V × V in 𝓝 (x,a,b),
      ‖duo r s z.1 z.2.1 z.2.2 - z.2.1‖^2 = r ∧
      ‖duo r s z.1 z.2.1 z.2.2 - z.2.2‖^2 = s := by
  have bent : Bent a b x := reg
  have ab : a ≠ b := fun e => bent.flip.not_parallel 0 (by rw [e,sub_self,zero_smul])
  have xa : x ≠ a := fun e => bent.not_parallel 0 (by rw [e,sub_self,zero_smul])
  have xb : x ≠ b := fun e => bent.not_parallel 1 (by rw [e,one_smul])
  let u := Real.sqrt r
  let v := Real.sqrt s
  have hx : ‖x-a‖ = u := by unfold u; rw [← ha,Real.sqrt_sq (norm_nonneg _)]
  have hy : ‖x-b‖ = v := by unfold v; rw [← hb,Real.sqrt_sq (norm_nonneg _)]
  have hu := (norm_pos_iff.mpr (sub_ne_zero.mpr xa)).trans_eq hx
  have hv := (norm_pos_iff.mpr (sub_ne_zero.mpr xb)).trans_eq hy
  have tri := Net.strict_of_bent bent.flip xa.symm ab xb
  rw [norm_sub_rev a x,hx,hy] at tri
  obtain ⟨h1,h2,h3⟩ := tri
  have dn := norm_pos_iff.mpr (sub_ne_zero.mpr ab.symm)
  let W : V × V × V → V := fun z =>
    radialProjection (z.1-center z.2.1 z.2.2 u v) (z.2.2-z.2.1)
  have nz : W (x,a,b) ≠ 0 := by
    obtain ⟨ort,len⟩ := circle_radial a b u v hu hv ab h1 h2 h3 hx hy
    have seed : W (x,a,b) = x-center a b u v := by simp [W,radialProjection,ort]
    rw [seed,← norm_ne_zero_iff,len]
    exact (height_spec hu hv ab h1 h2 h3).1.ne'
  have cw : ContinuousAt W (x,a,b) := by
    unfold W radialProjection center fraction
    fun_prop (disch := simp only; positivity)
  refine ⟨(move_spec a b u v hu hv ab h1 h2 h3 hx hy).1,?_,?_⟩
  · change ContinuousAt (fun z => center z.2.1 z.2.2 u v +
      height z.2.1 z.2.2 u v • (‖W z‖⁻¹ • W z)) (x,a,b)
    have unit : ContinuousAt (fun z => ‖W z‖⁻¹ • W z) (x,a,b) :=
      (cw.norm.inv₀ (norm_ne_zero_iff.mpr nz)).smul cw
    unfold center height fraction
    fun_prop (disch := simp only; positivity)
  have dist : ContinuousAt (fun z : V × V × V => ‖z.2.1-z.2.2‖) (x,a,b) := by fun_prop
  have p1 : ∀ᶠ z : V × V × V in 𝓝 (x,a,b), u-v < ‖z.2.1-z.2.2‖ :=
    dist.eventually (lt_mem_nhds (show u-v < ‖a-b‖ by linarith only [h1]))
  have p2 : ∀ᶠ z : V × V × V in 𝓝 (x,a,b), v-u < ‖z.2.1-z.2.2‖ :=
    dist.eventually (lt_mem_nhds (show v-u < ‖a-b‖ by linarith only [h2]))
  have p3 : ∀ᶠ z : V × V × V in 𝓝 (x,a,b), ‖z.2.1-z.2.2‖ < u+v :=
    dist.eventually (gt_mem_nhds h3)
  filter_upwards [p1,p2,p3,cw.eventually_ne nz] with z h g f w
  have ends : z.2.1 ≠ z.2.2 := by
    intro e
    rw [e,sub_self,norm_zero] at h g
    linarith only [h,g]
  obtain ⟨i,j⟩ := move_places z.1 z.2.1 z.2.2 u v z.2 hu hv ends
    (by linarith only [h]) (by linarith only [g]) f w
  exact ⟨congrArg (fun q : ℝ => q^2) (i.trans hx.symm) |>.trans ha,
    congrArg (fun q : ℝ => q^2) (j.trans hy.symm) |>.trans hb⟩

assert_kernel_only mono_spec
assert_kernel_only duo_spec
end
end TetraStereo.Combinatorics.Universal.Packing
