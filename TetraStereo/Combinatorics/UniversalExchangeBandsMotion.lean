import TetraStereo.Combinatorics.UniversalExchangeBands
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Every finite union of divisibility conditions occurs on a decorated ring -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands
open UniversalStereo Set

variable {n : ℕ} [NeZero n] {ds : List ℕ} {d : ℕ}

def height (d : ℕ) (i : Site n) : ℝ :=
  if i.2 then if d ∣ i.1.val then 2 else 1 else 0

noncomputable def pose (d : ℕ) (u : Circle) (v : XYZ (Site n)) : ℝ :=
  let w : ℂ := (u * ZMod.toCircle v.1.1 : Circle)
  ![w.re,w.im,height d v.1] v.2

theorem pos_at (d : ℕ) (u : Circle) (i : Site n) (k : Fin 3) :
    decode (pose d u) i k = ![((u * ZMod.toCircle i.1 : Circle) : ℂ).re,
      ((u * ZMod.toCircle i.1 : Circle) : ℂ).im,height d i] k := rfl

theorem distinct (d : ℕ) (u : Circle) :
    Function.Injective (decode (pose (n := n) d u)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ e
  have f : (u * ZMod.toCircle i : Circle) = u * ZMod.toCircle j := by
    apply Subtype.ext
    exact Complex.ext (congrArg (fun v => v.ofLp 0) e) (congrArg (fun v => v.ofLp 1) e)
  have ij := ZMod.injective_toCircle (mul_left_cancel f)
  subst j
  have h : height d (i,b) = height d (i,c) := congrArg (fun v => v.ofLp 2) e
  cases b <;> cases c <;> simp [height] at h ⊢ <;> split at h <;> norm_num at h

theorem pose_fits (d : ℕ) (u : Circle) : Fits d (0 : ZMod n) (pose d u) := by
  intro i
  simp only [rod,eval_pairSquare,← real_inner_self_eq_norm_sq,PiLp.inner_apply,sub_zero]
  by_cases h : d ∣ i.val <;> norm_num [h,Fin.sum_univ_succ,pos_at,height,Matrix.cons_val_two]

theorem pose_mem (h : d ∈ ds) (u : Circle) : pose d u ∈ space n ds :=
  (mem_iff _).mpr ⟨distinct _ _,d,h,0,pose_fits _ _⟩

theorem pose_cont (n d : ℕ) [NeZero n] : Continuous (pose (n := n) d) := by
  apply continuous_pi
  rintro ⟨i,k⟩
  have c : Continuous (fun u : Circle => ((u * ZMod.toCircle i.1 : Circle) : ℂ)) :=
    continuous_subtype_val.comp (continuous_id.mul continuous_const)
  fin_cases k
  · exact Complex.continuous_re.comp c
  · exact Complex.continuous_im.comp c
  exact continuous_const

theorem rotate (h : d ∈ ds) (u : Circle) :
    JoinedIn (space n ds) (pose d 1) (pose d u) := by
  have r : JoinedIn univ (0:ℝ) (Complex.arg u) :=
    joinedIn_univ.mpr (PathConnectedSpace.joined _ _)
  have b := r.map Circle.exp.continuous
  rw [Circle.exp_zero,Circle.exp_arg] at b
  apply (b.map (pose_cont n d)).mono
  rintro _ ⟨v,_,rfl⟩
  exact pose_mem h v

theorem residue (hd : d ∣ n) (i : ZMod n) :
    d ∣ i.val ↔ ZMod.castHom hd (ZMod d) i = 0 := by
  rw [← ZMod.natCast_eq_zero_iff,← map_natCast (ZMod.castHom hd (ZMod d)),ZMod.natCast_zmod_val]

theorem rotate_eq (hd : d ∣ n) {k : ℕ} (hk : d ∣ k) :
    act (step n ^ k) (pose d 1) = pose d (ZMod.toCircle (-(k : ZMod n))) := by
  rw [step_pow]
  funext v
  change decode (act (shift (k : ZMod n)) (pose d 1)) v.1 v.2 =
    decode (pose d (ZMod.toCircle (-(k : ZMod n)))) v.1 v.2
  rw [decoded,pos_at,pos_at]
  have bij : d ∣ (v.1.1 - (k : ZMod n)).val ↔ d ∣ v.1.1.val := by
    rw [residue hd,residue hd,map_sub,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hk,sub_zero]
  simp only [height,bij,one_mul]
  simp only [sub_eq_add_neg,add_comm v.1.1,AddChar.map_add_eq_mul]

theorem period (h : d ∈ ds) (hd : d ∣ n) (k : ℕ) :
    Moves (marking n) (space n ds) (pose d 1) (step n ^ k) ↔ d ∣ k := by
  refine ⟨necessary hd (pose_fits _ _),fun hk => ⟨?_,?_⟩⟩
  · rw [step_pow]; exact symmetry _
  rw [rotate_eq hd hk]
  exact rotate h _

theorem spectrum (divs : ∀ d ∈ ds, d ∣ n) (k : ℕ) :
    k ∈ possible (marking n) (space n ds) (step n) ↔ ∃ d ∈ ds, d ∣ k := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨_,d,b,a,f⟩ := (mem_iff _).mp h.2.source_mem
    exact ⟨d,b,necessary (divs d b) f h⟩
  rintro ⟨d,b,u⟩
  exact ⟨_,(period b (divs d b) k).mpr u⟩

assert_kernel_only distinct
assert_kernel_only pose_fits
assert_kernel_only pose_mem
assert_kernel_only pose_cont
assert_kernel_only rotate
assert_kernel_only residue
assert_kernel_only rotate_eq
assert_kernel_only period
assert_kernel_only spectrum
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands
