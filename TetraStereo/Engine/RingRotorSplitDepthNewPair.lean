import TetraStereo.Engine.RingRotorSplitDepthNewRetro

/-! # The two retrospective records give an online sandwich

When both orientations reach fraction β, the unshifted certificate in
either orientation has already attained a positive fixed fraction.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

open Mirror
variable {β : ℝ}

theorem Online.reversed (H : Online μ ℱ X K v) : Online μ ℱ (-X) K v := by
  refine ⟨⟨fun i => (H.measurable i).neg,?_,?_,?_,?_,H.nondegenerate,H.nonneg⟩,
    fun i => (H.adapted i).neg,?_,?_⟩
  · exact H.independent.comp (γ := fun _ => ℝ) (fun _ x => -x) (fun _ => measurable_id.neg)
  · intro i
    simpa only [Pi.neg_apply,abs_neg] using H.bounded i
  · intro i
    simp only [Pi.neg_apply,integral_neg,H.centered,neg_zero]
  · intro i
    simpa only [Pi.neg_apply,neg_sq] using H.spread i
  · intro i Y hm
    exact (H.fresh i Y hm).comp measurable_id measurable_id.neg
  · intro i
    simp only [Pi.neg_apply,neg_sq,H.square]

def later (X : ℕ → Ω → ℝ) (a β L : ℝ) (ω : Ω) :=
  max (hindsight X a β L ω) (hindsight (-X) a β L ω)

def both (X : ℕ → Ω → ℝ) (a β L : ℝ) (ω : Ω) :=
  max (firstCert X a β L ω) (firstCert (-X) a β L ω)

theorem Online.both_rule (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb' : β < 1) (L : ℝ) :
    Rule ℱ (both X a β L) := by
  intro n
  have he : {ω | both X a β L ω ≤ n} =
      {ω | firstCert X a β L ω ≤ n} ∩ {ω | firstCert (-X) a β L ω ≤ n} := by
    ext ω
    simp [both]
  rw [he]
  exact (H.online_cert ha ha' hb' L n).inter (H.reversed.online_cert ha ha' hb' L n)

theorem discount_algebra {d c x y P Q R : ℝ}
    (hb : 0 < β) (hb' : β < 1) (hd : 0 < d) (hc : 0 < c) (hx : c ≤ x)
    (hy : 0 ≤ y) (_hp : 0 < P) (hq : 0 < Q) (hu : β*P ≤ x) (hv : β*Q ≤ y)
    (he : R = (P+d)*(Q+d)) (hf : 0 < R/(y+d)-d) :
    β^2*c/(c+d) ≤ x / (R/(y+d)-d) := by
  have hx' := hc.trans_le hx
  have hlo := mul_le_mul (show β*(P+d) ≤ x+d by nlinarith)
    (show β*(Q+d) ≤ y+d by nlinarith) (by positivity) (by positivity)
  have hci : c*(x+d) ≤ x*(c+d) := by nlinarith only [mul_le_mul_of_nonneg_left hx hd.le]
  rw [le_div_iff₀ hf,he]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hlo hc.le,
    mul_le_mul_of_nonneg_right hci (add_pos_of_nonneg_of_pos hy hd).le,
    show 0 ≤ β^2*c*d*(y+d) by positivity]

def discount (K a β : ℝ) := β^2*floorJ K a/(floorJ K a+offset a)

theorem discount_mem (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) (K : ℝ) :
    discount K a β ∈ Ioo 0 β := by
  have hd := offset_pos ha ha'
  have hf := floor_pos ha K
  unfold discount
  refine ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  nlinarith only [mul_lt_mul_of_pos_right hb' (mul_pos hb hf),mul_pos hb hd]

omit [MeasurableSpace Ω] in
theorem pair_lower (X : ℕ → Ω → ℝ) (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β)
    (hb' : β < 1) (hL : 0 < L) (ω : Ω) (hw : ∀ i, |X i ω| ≤ K) :
    firstCert X a (discount K a β) L ω ≤ later X a β L ω := by
  let z := listRatio X ω
  have hz : ∀ i, 0 < z i := fun _ => exp_pos _
  have ht := exp_pos (-(2*L))
  have hd := offset_pos ha ha'
  have hf := floor_pos ha K
  have hp := total_pos ha ha' ht hz
  have hq := total_pos ha ha' ht (dual_pos hz)
  let n := later X a β L ω
  have hm : β * total a (exp (-(2*L))) z ≤ value a (exp (-(2*L))) z n :=
    (retrospect X L ha ha' hb' ω).1.trans (increasing ha ht hz (le_max_left _ _))
  have hm' : β * total a (exp (-(2*L))) (dual z) ≤ value a (exp (-(2*L))) (dual z) n := by
    rw [show dual z = listRatio (-X) ω from (dual_neg X ω).symm]
    exact (retrospect (-X) L ha ha' hb' ω).1.trans (increasing ha ht
      (r := listRatio (-X) ω) (fun _ => exp_pos _) (le_max_right _ _))
  have hn : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hm
    exact (mul_pos hb hp).not_ge hm
  have hy := nonneg ha ht (initial_pos (dual_pos hz) n)
  have hu := hp.trans_le (upper_bound ha ha' ht hz n)
  have hg := (discount_mem ha ha' hb hb' K).2.trans hb'
  refine (cert_stop X L ha ha' hg ω).2 n ?_
  exact discount_algebra hb hb' hd hf (floor_score ha hL hw hn) hy hp hq hm hm'
    (infinite_product ha ha' ht hz).symm hu

assert_kernel_only pair_lower
assert_kernel_only Online.both_rule
end TetraStereo.Engine.RingSaddle.Depth
