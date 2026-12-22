import TetraStereo.Engine.RingRotorSplitRetroRange
import TetraStereo.Engine.RingRotorSplitResponseGain

/-! # Comparing the symmetric calibration to two constant displacement variances -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

open Response.Clock
variable {u k : ℝ} {ω : Ω} {f : ℝ → ℝ} {w : ℕ → Ω} {ℓ : ℕ → ℝ}
variable {S : ℕ → ℕ → ℝ} {T p q d : ℝ}

theorem anti_step {e b x y : ℝ} (he : 0 < e) (hb : 0 < b) (hs : b ≤ e)
    (hx : 0 ≤ x) (hy : x ≤ y) (r a : ℝ) :
    Bridge.step a e r x ≤ Bridge.step a b r y := by
  simpa only [one_mul] using scaled_step (a := a) (r := r) hb he (le_refl 1)
    (by simpa using hs) hx (hx.trans hy) (by simpa using hy)

omit [MeasurableSpace Ω] in
theorem compare_prefix (ha : 0 ≤ a) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (he : ∀ i, 1/c ≤ calibrated X a L ω i ∧ calibrated X a L ω i ≤ 1/b) (n : ℕ) :
    read a (fun j => pos X j ω) (some n) b ≤ score X a L n ω ∧
    score X a L n ω ≤ read a (fun j => pos X j ω) (some n) c := by
  let R := listRatio X ω
  let A (s : List ℕ) := (Mirror.pair a (exp (-(2*L))) (s.map R)).1
  let D (s : List ℕ) := Bridge.Scale.value a (s.map (row (fun j => pos X j ω)))
  have hp (s : List ℕ) : 0 ≤ A s := by
    apply Mirror.nonneg ha (exp_pos _)
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact exp_pos _
  have hd (s : List ℕ) : 0 ≤ D s b := by
    apply Bridge.Scale.nonneg _ _ hb
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact zero_le_one
  change D (List.range n) b ≤ A (List.range n) ∧ A (List.range n) ≤ D (List.range n) c
  generalize List.range n = s
  induction s with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons i s ih =>
    have hrow : row (fun j => pos X j ω) i = (R i,1) := by
      simp [row,pos_step,R,listRatio,ratios]
    have hx (t : ℝ) : D (i::s) t = Bridge.step a (1/t) (R i) (D s t) := by
      simp only [D,Bridge.Scale.value,List.map_cons,hrow,Bridge.precision]
    rw [hx,hx]
    have hi : 0 < calibrated X a L ω i := Mirror.epos ha (exp_pos _) (exp_pos _)
    exact ⟨anti_step (by positivity) hi (he i).2 (hd s) ih.1 (R i) a,
      anti_step hi (by positivity) (he i).1 (hp s) ih.2 (R i) a⟩

omit [MeasurableSpace Ω] in
theorem compare_score (ha : 0 ≤ a) (hw : ∀ i, |X i ω| ≤ K) (L d : ℝ) (n : ℕ) :
    read a (fun j => pos X j ω) (some n) (exp (2*d)/cap a K * exp (2*L)) ≤
      score X a (L+d) n ω ∧
    score X a (L+d) n ω ≤
      read a (fun j => pos X j ω) (some n) (2*exp (2*d) * exp (2*L)) := by
  have hc := zero_lt_one.trans_le (cap_ge ha K)
  apply compare_prefix ha (by positivity) (by positivity)
  intro i
  change _ ≤ exp (-(2*(L+d))) * Mirror.weight a (exp (X i ω)) ∧
    exp (-(2*(L+d))) * Mirror.weight a (exp (X i ω)) ≤ _
  have hl : 1/2 ≤ Mirror.weight a (exp (X i ω)) := by
    unfold Mirror.weight
    nlinarith only [one_le_mul_of_one_le_of_one_le
      (show 1 ≤ 1+a^2 by nlinarith) (show 1 ≤ 1+exp (X i ω)^2 by nlinarith),
      show 0 ≤ 2*a*exp (X i ω) by positivity]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (exp_pos _).le)
    rw [exp_neg,mul_add,exp_add]
    exact le_of_eq (by field_simp)
  · refine (mul_le_mul_of_nonneg_left (weight_cap ha (abs_le.mp (hw i)).2) (exp_pos _).le).trans ?_
    rw [exp_neg,mul_add,exp_add]
    exact le_of_eq (by field_simp)

omit [MeasurableSpace Ω] in
theorem compare_target (ha : 0 ≤ a) (ha' : a < 1) (hw : ∀ i, |X i ω| ≤ K) (L d : ℝ) :
    read a (fun j => pos X j ω) none (exp (2*d)/cap a K * exp (2*L)) ≤
      target X a (L+d) ω ∧
    target X a (L+d) ω ≤
      read a (fun j => pos X j ω) none (2*exp (2*d) * exp (2*L)) := by
  have ht := exp_pos (-(2*(L+d)))
  have hr : ∀ i, 0 < listRatio X ω i := fun i => exp_pos _
  constructor
  · exact ciSup_le fun n => (compare_score ha hw L d n).1.trans (Mirror.partial_le ha ha' ht hr n)
  · refine ciSup_le fun n => (compare_score ha hw L d n).2.trans ?_
    exact le_ciSup (Bridge.Scale.prefix_bounded a (z := row (fun j => pos X j ω))
      (fun _ => zero_le_one) zero_lt_one (show 0 < 2*exp (2*d)*exp (2*L) by positivity)) n

assert_kernel_only compare_target

end TetraStereo.Engine.RingSaddle.Depth
