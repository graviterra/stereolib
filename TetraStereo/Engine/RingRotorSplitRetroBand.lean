import TetraStereo.Engine.RingRotorSplitRetroSuffix

/-! # Two barrier tests for the realized retrospective prefix -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

open Mirror

def draw (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := high X n ω - pos X n ω

omit [MeasurableSpace Ω] in
theorem draw_bounds (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ draw X n ω ∧ draw X n ω ≤ span X n ω := by
  obtain ⟨hl,hh⟩ := inside (X := X) ω (le_refl n)
  unfold draw span
  constructor <;> linarith

omit [MeasurableSpace Ω] in
theorem hi_attained (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∃ i ≤ n, pos X i ω = high X n ω := by
  induction n with
  | zero => exact ⟨0,le_rfl,pos_zero _⟩
  | succ n ih =>
    rw [high]
    rcases max_choice (high X n ω) (pos X (n+1) ω) with h|h
    · obtain ⟨i,hi,he⟩ := ih
      exact ⟨i,by omega,he.trans h.symm⟩
    · exact ⟨_,le_rfl,h.symm⟩

omit [MeasurableSpace Ω] in
theorem peak_exit {n : ℕ} {ω : Ω} (hr : span X n ω < L) (hd : 0 < draw X n ω) :
    0 < n ∧ high X n ω ≤ stopped X L (high X n ω) (n-1) ω := by
  obtain ⟨i,hi,he⟩ := hi_attained X n ω
  have hi' : i < n := lt_of_le_of_ne hi (by intro he'; rw [he'] at he; unfold draw at hd; linarith)
  obtain ⟨k,hk,hp,hb,hl⟩ := first (fun i => X i ω) L (high X n ω) (n-1)
  refine ⟨by omega,?_⟩
  unfold stopped
  rw [hp]
  change high X n ω ≤ pos X k ω
  by_contra! hh
  have hin : pos X k ω ∈ Ico (high X n ω-L) (high X n ω) :=
    ⟨by unfold span at hr; linarith only [hr,(inside (X := X) ω (show k ≤ n by omega)).1],hh⟩
  have hk' := hl.resolve_right (not_not.mpr hin)
  rcases lt_or_eq_of_le (show i ≤ k by omega) with e|e
  · exact (hb i e).2.ne he
  · rw [e] at he; exact hh.ne he

omit [MeasurableSpace Ω] in
theorem noise_path (ha : 0 ≤ a) (ω : Ω) (hw : ∀ i, |X i ω| ≤ K)
    (hs : a*(exp (-(2*L))*cap a K) ≤ 2*exp (-K)) :
    let e := calibrated X a L ω
    (∀ i, 0 < e i) ∧ (∀ i, e i ≤ cap a K * exp (-(2*L))) ∧
    (∀ i, exp (-(2*L))/2 ≤ e i) ∧ ∀ i, a * e i ≤ 2 * exp (X i ω) := by
  have hu (i : ℕ) : calibrated X a L ω i ≤ exp (-(2*L))*cap a K :=
    mul_le_mul_of_nonneg_left (weight_cap ha (abs_le.mp (hw i)).2) (exp_pos _).le
  refine ⟨fun i => epos ha (exp_pos _) (exp_pos _),fun i => (hu i).trans_eq (mul_comm _ _),?_,?_⟩
  · intro i
    change _ ≤ exp (-(2*L))*weight a (exp (X i ω))
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    unfold weight
    nlinarith only [sq_nonneg a,sq_nonneg (exp (X i ω)),show 0 ≤ 2*a*exp (X i ω) by positivity,
      show 0 ≤ a^2*exp (X i ω)^2 by positivity]
  · intro i
    exact (mul_le_mul_of_nonneg_left (hu i) ha).trans (hs.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp (hw i)).1) (by norm_num)))

theorem charge_mono (a K : ℝ) {m n : ℕ} (h : m ≤ n) :
    (m:ℝ)+1 ≤ charge a K n ∧ charge a K m ≤ charge a K n := by
  have hi : (m:ℝ) ≤ n := by exact_mod_cast h
  have hh := envelope_one a K
  unfold charge
  constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) m]

omit [MeasurableSpace Ω] in
theorem upper_catches (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1)
    (hL : 0 < L) (hs : a*(exp (-(2*L))*cap a K) ≤ 2*exp (-K))
    {n N : ℕ} (hn : n ≤ N) {ω : Ω} (hw : ∀ i, |X i ω| ≤ K)
    (hq : 4*cap a K*(charge a K N)^2 < β * exp (2*δ))
    (hu : high X n ω + δ ≤ stopped X L (high X n ω + δ) N ω) :
    n < hindsight X a β L ω := by
  obtain ⟨he,he',_⟩ := noise_path ha ω hw hs
  have hhh : ∀ j ≤ n, walk (fun i => X i ω) j ≤ high X n ω + δ - δ :=
    fun j hj => (inside (X := X) ω hj).2.trans_eq (add_sub_cancel_right _ _).symm
  have hlt := fail_compare (prefix_upper ha ha'.le he hhh)
    (full_after_exit ha hL he (cap_ge ha K) he' hw hu)
    (le_trans (le_add_of_nonneg_right zero_le_one) (charge_mono a K hn).1)
    (zero_lt_one.trans (charge_gt _ _ _)) (zero_lt_one.trans_le (cap_ge ha K)) hb hq
  simp only [fullJ,prefixJ,calibrated,listRatio,Launch.symmetric_prefix] at hlt
  exact lt_of_not_ge fun e => hlt.not_ge ((retrospect X L ha ha' hb' ω).1.trans
    (increasing ha (exp_pos _) (r := listRatio X ω) (fun _ => exp_pos _) e))

omit [MeasurableSpace Ω] in
theorem lower_score (ha : 0 ≤ a) (hL : 0 < L)
    (hs : a*(exp (-(2*L))*cap a K) ≤ 2*exp (-K))
    {n N : ℕ} (hn : n ≤ N) {ω : Ω} (hw : ∀ i, |X i ω| ≤ K)
    (hr : span X n ω < L) (hd : 0 < draw X n ω) :
    exp (2*high X n ω) ≤ charge a K N * (cap a K * score X a L n ω) := by
  obtain ⟨he,he',_⟩ := noise_path ha ω hw hs
  obtain ⟨hp,hu⟩ := peak_exit hr hd
  have hi := upper_info ha hL hw (n := n-1) (N := some n) (show n-1 < n by omega) hu
  rw [record] at hi
  have hy := prefix_lower he (cap_ge ha K) he' a (fun i => X i ω) n
  simp only [prefixJ,calibrated,listRatio,Launch.symmetric_prefix] at hy
  exact hi.trans (mul_le_mul (charge_mono a K (show n-1 ≤ N by omega)).2 hy
    (Bridge.info_nonneg _ (exp_pos _).le _) (zero_le_one.trans (charge_gt _ _ _).le))

assert_kernel_only lower_score
assert_kernel_only upper_catches

end TetraStereo.Engine.RingSaddle.Depth
