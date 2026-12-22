import TetraStereo.Engine.RingRotorSplitProfileNew
import TetraStereo.Engine.RingRotorSplitConcaveSpeed

/-!
# Sharp local speed and global passage width

The two-scale odds inequalities for the innovation minimum imply the
differential inequalities directly. This applies to finite and infinite
records without assuming a spectral representation.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse
open Bridge.Scale

def inverseScale (K : Curve) (t : ℝ) := K (1/t)

structure Admissible (K : Curve) : Prop where
  analytic : AnalyticOnNhd ℝ K (Ioi 0)
  positive : Pos K
  shape : Shape (inverseScale K)

variable {K : Curve} {a : ℝ}

theorem calibrated_shape (l : List Pair) (h : ∀ p ∈ l, p.v = a) :
    Shape (inverseScale (record l)) := by
  let f := fun p : Pair => (p.u, (1:ℝ))
  have he : inverseScale (record l) = value a (l.map f) := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      have hv := h p (List.mem_cons_self ..)
      have hi := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
      funext t
      change Bridge.step p.v (1/t) p.u (inverseScale (record l) t) =
        Bridge.step a (1/t) p.u (value a (l.map f) t)
      rw [hi,hv]
  rw [he]
  apply finite_shape
  intro z hz
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
  exact zero_le_one

theorem finite_admissible (p : Pair) (l : List Pair)
    (h : ∀ z ∈ p::l, z.v = a) : Admissible (record (p :: l)) :=
  ⟨analytic_record _,record_pos _ _,calibrated_shape _ h⟩

theorem infinite_admissible (S : ℕ → Pair)
    (h : ∀ i, (S i).v = a) : Admissible (infoAt S 0) := by
  have hs (n i : ℕ) : ∀ p ∈ Inverse.segment S i n, p.v = a := by
    induction n generalizing i with
    | zero => simp [Inverse.segment]
    | succ n ih => simp [Inverse.segment,h]
                   exact ih (i+1)
  refine ⟨analytic_info _ _,info_pos _ _,shape_limit
    (fun n => calibrated_shape _ (hs n 0)) ?_⟩
  intro u hu
  simp only [inverseScale,segment_record]
  exact converges _ _ (one_div_pos.mpr hu)

namespace Admissible
variable (h : Admissible K)

theorem energy_eq (K : Curve) :
    energy K = fun s => log (inverseScale K (exp (2*s))) / 2 := by
  ext s
  simp [energy,inverseScale,neg_mul,exp_neg,one_div]

include h

theorem slope_eq (s : ℝ) : slope K s = response (inverseScale K) (exp (2*s)) := by
  rw [slope,energy_eq]
  exact (h.shape.log_deriv s (h.positive _ (one_div_pos.mpr (exp_pos _)))).deriv

theorem slope_bounds (s : ℝ) : slope K s ∈ Icc 0 1 := by
  rw [h.slope_eq]
  exact h.shape.bounds (exp_pos _)

theorem analytic_slope (s : ℝ) : AnalyticAt ℝ (slope K) s :=
  (energy_analytic h.analytic h.positive s).deriv

theorem odds {s t : ℝ} (hst : s ≤ t) :
    let u := slope K s
    let v := slope K t
    v*(1-u) ≤ exp (2*(t-s))*u*(1-v) ∧
      u*(1-v) ≤ exp (2*(t-s))*v*(1-u) := by
  have he := h.shape.odds (exp_pos (2*s)) (h.positive _ (one_div_pos.mpr (exp_pos (2*s))))
    (show 1 ≤ exp (2*(t-s)) from one_le_exp_iff.mpr (by linarith))
  rw [← exp_add,show 2*(t-s)+2*s = 2*t by ring] at he
  rw [h.slope_eq,h.slope_eq]
  exact he

omit h in
private theorem compare {f g : ℝ → ℝ} {s a b : ℝ} (hf : HasDerivAt f a s)
    (hg : HasDerivAt g b s) (he : f s = g s) (hle : ∀ t > s, f t ≤ g t) : a ≤ b := by
  refine le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
    (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field,slope_def_field,he]
  exact div_le_div_of_nonneg_right (sub_le_sub (hle t ht) le_rfl) (sub_pos.mpr ht).le

/-- Pointwise speed in the manuscript's s parameter, from the secant inequality. -/
theorem speed (s : ℝ) :
    -2*slope K s*(1-slope K s) ≤ deriv (slope K) s ∧
    deriv (slope K) s ≤ 2*slope K s*(1-slope K s) := by
  have hd := (h.analytic_slope s).differentiableAt.hasDerivAt
  have he : HasDerivAt (fun t => exp (2*(t-s))) 2 s := by
    simpa using (((hasDerivAt_id' s).sub_const s).const_mul (2:ℝ)).exp
  have hn := hd.const_sub 1
  have ha := compare (hd.mul_const (1-slope K s))
    ((he.mul_const (slope K s)).mul hn) (by simp) fun _ ht => (h.odds ht.le).1
  have hb := compare (hn.const_mul (slope K s))
    ((he.mul hd).mul_const (1-slope K s)) (by simp) fun _ ht => (h.odds ht.le).2
  simp only [sub_self,mul_zero,exp_zero] at ha hb
  constructor <;> linarith only [ha,hb]

/-- The distance lower bound holds between any two such levels, even
if the response oscillates between them. -/
theorem width {s t d : ℝ} (hst : s ≤ t) (hd : 0 < d) (hd' : d < 1)
    (hp : (slope K s = d ∧ slope K t = 1-d) ∨
      (slope K s = 1-d ∧ slope K t = d)) :
    log ((1-d)/d) ≤ t-s := by
  have ha := h.odds hst
  dsimp only at ha
  have hb : (1-d)^2 ≤ exp (2*(t-s))*d^2 := by
    rcases hp with ⟨hu,hv⟩|⟨hu,hv⟩ <;> rw [hu,hv] at ha <;> linarith only [ha.1,ha.2]
  rw [← mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2),← exp_le_exp,
    two_mul (log _),exp_add,exp_log (div_pos (sub_pos.mpr hd') hd),← sq,div_pow,
    div_le_iff₀ (by positivity)]
  exact hb

end Admissible

assert_kernel_only finite_admissible
assert_kernel_only infinite_admissible
assert_kernel_only Admissible.speed
assert_kernel_only Admissible.width
end TetraStereo.Engine.RingSaddle.Profile
end
