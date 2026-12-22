import TetraStereo.Engine.RingRotorSplitDepthNewMean

/-! # First retrospective times and reversal of the logarithmic schedule -/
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

open Classical in
def hindsight (X : ℕ → Ω → ℝ) (a β L : ℝ) (ω : Ω) :=
  if h : ∃ n, β * target X a L ω ≤ score X a L n ω then Nat.find h else 0

omit [MeasurableSpace Ω] in
theorem retrospect (X : ℕ → Ω → ℝ) (L : ℝ)
    (ha : 0 ≤ a) (ha' : a < 1) (hb' : β < 1) (ω : Ω) :
    β * target X a L ω ≤ score X a L (hindsight X a β L ω) ω ∧
      ∀ n, β * target X a L ω ≤ score X a L n ω → hindsight X a β L ω ≤ n := by
  classical
  have h : ∃ n, β * target X a L ω ≤ score X a L n ω := by
    refine ⟨firstCert X a β L ω,le_of_not_gt ?_⟩
    intro e
    have hx : ω ∈ failure X a β (firstCert X a β) L := e
    rw [no_failure X ha ha' hb' L] at hx
    exact hx
  rw [hindsight,dif_pos h]
  exact ⟨Nat.find_spec h,fun _ h' => Nat.find_min' h h'⟩

omit [MeasurableSpace Ω] in
theorem retro_le (X : ℕ → Ω → ℝ) (L : ℝ)
    (ha : 0 ≤ a) (ha' : a < 1) (hb' : β < 1) (ω : Ω) :
    hindsight X a β L ω ≤ firstCert X a β L ω := by
  refine (retrospect X L ha ha' hb' ω).2 _ (le_of_not_gt ?_)
  intro h
  have hx : ω ∈ failure X a β (firstCert X a β) L := h
  rw [no_failure X ha ha' hb' L] at hx
  exact hx

omit [MeasurableSpace Ω] in
theorem dual_neg (X : ℕ → Ω → ℝ) (ω : Ω) : listRatio (-X) ω = dual (listRatio X ω) := by
  funext i
  simp [listRatio,ratios,dual,exp_neg]

omit [MeasurableSpace Ω] in
theorem neg_span (X : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) : span (-X) n ω = span X n ω := by
  have he (i : ℕ) : pos (-X) i ω = -pos X i ω := by
    induction i with
    | zero => rw [pos_zero,pos_zero,neg_zero]
    | succ i ih => simp only [pos_step,ih,Pi.neg_apply]; ring
  have hr : high (-X) n ω = -low X n ω ∧ low (-X) n ω = -high X n ω := by
    induction n with
    | zero => simp [high,low]
    | succ i ih =>
                   simp only [high,low,ih.1,ih.2,he]
                   constructor
                   · rcases le_total (low X i ω) (pos X (i+1) ω) with hl|hl
                     · rw [min_eq_left hl,max_eq_left (neg_le_neg hl)]
                     · rw [min_eq_right hl,max_eq_right (neg_le_neg hl)]
                   · rcases le_total (high X i ω) (pos X (i+1) ω) with hl|hl
                     · rw [max_eq_right hl,min_eq_right (neg_le_neg hl)]
                     · rw [max_eq_left hl,min_eq_left (neg_le_neg hl)]
  rw [span,span,hr.1,hr.2]
  ring

theorem score_meas {n : ℕ} (hn : ∀ i < n, Measurable (X i)) (a L : ℝ) :
    Measurable (score X a L n) := by
  let R := fun i ω => listRatio X ω i
  let F := fun (s : List ℕ) (ω : Ω) =>
    (pair a (exp (-(2*L))) (s.map (fun i => R i ω))).1
  have hm (s : List ℕ) (hs : ∀ i ∈ s, i < n) : Measurable (F s) := by
    induction s with
    | nil => exact measurable_const
    | cons i s ih =>
      rw [List.forall_mem_cons] at hs
      have hi : Measurable (R i) := (hn i hs.1).exp
      have hx := ih hs.2
      unfold F at *
      simp only [List.map_cons,pair,Bridge.step,weight]
      fun_prop
  exact hm (List.range n) (fun _ h => List.mem_range.mp h)

theorem retro_meas (hm : ∀ i, Measurable (X i))
    (ha : 0 ≤ a) (ha' : a < 1) (hb' : β < 1) (L : ℝ) :
    Measurable (hindsight X a β L) := by
  have hs (n : ℕ) : Measurable (score X a L n) := score_meas (fun i _ => hm i) _ _
  have ht : Measurable (target X a L) := Measurable.iSup hs
  have hv (n : ℕ) : MeasurableSet {ω | hindsight X a β L ω ≤ n} := by
    have h : {ω | hindsight X a β L ω ≤ n} = {ω | β * target X a L ω ≤ score X a L n ω} := by
      ext ω
      obtain ⟨hf,hg⟩ := retrospect X L ha ha' hb' ω
      exact ⟨fun hw => hf.trans (increasing ha (exp_pos _)
        (r := listRatio X ω) (fun _ => exp_pos _) hw),hg n⟩
    rw [h]
    exact measurableSet_le (measurable_const.mul ht) (hs n)
  refine measurable_to_nat fun y => ?_
  generalize hindsight X a β L y = i
  cases i with
  | zero =>
    change MeasurableSet {ω | hindsight X a β L ω = 0}
    simpa only [Nat.le_zero] using hv 0
  | succ n =>
    have he : hindsight X a β L ⁻¹' {n+1} = {ω | hindsight X a β L ω ≤ n+1} \
        {ω | hindsight X a β L ω ≤ n} := by ext; simp; omega
    rw [he]
    exact (hv _).diff (hv _)

assert_kernel_only retro_meas
assert_kernel_only retrospect
end TetraStereo.Engine.RingSaddle.Depth
