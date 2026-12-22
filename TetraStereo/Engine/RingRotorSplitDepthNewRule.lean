import TetraStereo.Engine.RingRotorSplitDepthNewWidth

/-! # The first unshifted certificate is an online rule -/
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

omit [MeasurableSpace Ω] in
theorem cert_exists (X : ℕ → Ω → ℝ) (L : ℝ)
    (ha : 0 ≤ a) (ha' : a < 1) (hb' : β < 1) (ω : Ω) :
    ∃ n, β ≤ fraction X a L n ω :=
  ((certificate_limit ha ha' (exp_pos (-(2*L))) (r := listRatio X ω) (fun _ => exp_pos _)).eventually
    (le_mem_nhds hb')).exists

open Classical in
def firstCert (X : ℕ → Ω → ℝ) (a β L : ℝ) (ω : Ω) :=
  if h : ∃ n, β ≤ fraction X a L n ω then Nat.find h else 0

omit [MeasurableSpace Ω] in
theorem cert_stop (X : ℕ → Ω → ℝ) (L : ℝ)
    (ha : 0 ≤ a) (ha' : a < 1) (hb' : β < 1) (ω : Ω) :
    β ≤ fraction X a L (firstCert X a β L ω) ω ∧
      ∀ n, β ≤ fraction X a L n ω → firstCert X a β L ω ≤ n := by
  classical
  have he := cert_exists X L ha ha' hb' ω
  rw [firstCert,dif_pos he]
  exact ⟨Nat.find_spec he,fun _ h => Nat.find_min' he h⟩

theorem Online.fraction_seen (H : Online μ ℱ X K v) (a L : ℝ) (n : ℕ) :
    Measurable[ℱ n] (fraction X a L n) := by
  let R := fun i ω => listRatio X ω i
  let F := fun (r : ℕ → Ω → ℝ) (s : List ℕ) (ω : Ω) =>
    (pair a (exp (-(2*L))) (s.map (fun i => r i ω))).1
  have hm (r : ℕ → Ω → ℝ) (hr : ∀ i < n, Measurable[ℱ n] (r i)) (s : List ℕ)
      (hs : ∀ i ∈ s, i < n) : Measurable[ℱ n] (F r s) := by
    induction s with
    | nil => exact measurable_const
    | cons i s ih =>
      rw [List.forall_mem_cons] at hs
      have hi := hr i hs.1
      have hx := ih hs.2
      unfold F at *
      simp only [List.map_cons,pair,Bridge.step,weight]
      fun_prop
  have hR : ∀ i < n, Measurable[ℱ n] (R i) :=
    fun i hi => ((H.adapted i).mono (ℱ.mono hi) le_rfl).exp
  have hv := hm R hR (List.range n) (fun _ h => List.mem_range.mp h)
  have hw := hm (fun i ω => 1/R i ω) (fun i hi => measurable_const.div (hR i hi))
    (List.range n) (fun _ h => List.mem_range.mp h)
  exact hv.div ((measurable_const.div (hw.add measurable_const)).sub measurable_const)

theorem Online.online_cert (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb' : β < 1) (L : ℝ) :
    Rule ℱ (firstCert X a β L) := by
  intro n
  have h : {ω | firstCert X a β L ω ≤ n} = ⋃ i ≤ n, {ω | β ≤ fraction X a L i ω} := by
    ext ω
    obtain ⟨hf,hm⟩ := cert_stop X L ha ha' hb' ω
    exact ⟨fun hw => mem_iUnion₂.mpr ⟨_,hw,hf⟩, fun hw => by
      obtain ⟨i,hi,hg⟩ := mem_iUnion₂.mp hw
      exact (hm i hg).trans hi⟩
  rw [h]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi => ℱ.mono hi _
    (measurableSet_le measurable_const (H.fraction_seen a L i))

omit [MeasurableSpace Ω] in
theorem no_failure (X : ℕ → Ω → ℝ) (ha : 0 ≤ a) (ha' : a < 1) (hb' : β < 1) (L : ℝ) :
    failure X a β (firstCert X a β) L = ∅ := by
  apply eq_empty_of_forall_notMem
  intro ω
  have hz : ∀ i, 0 < listRatio X ω i := fun _ => exp_pos _
  have ht := exp_pos (-(2*L))
  have h := (cert_stop X L ha ha' hb' ω).1.trans
    (every_continuation ha ha' ht hz hz rfl).2.2
  exact not_lt.mpr ((le_div_iff₀ (total_pos ha ha' ht hz)).mp h)

assert_kernel_only Online.online_cert
assert_kernel_only no_failure
end TetraStereo.Engine.RingSaddle.Depth
