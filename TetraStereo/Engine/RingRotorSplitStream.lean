import TetraStereo.Engine.RingRotorSplitInfinite
import Mathlib.Probability.ProductMeasure

/-! # The full forced trajectory as a measurable function of an iid bath -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch
open MeasureTheory ProbabilityTheory Filter Topology Set Bridge
open scoped ENNReal NNReal

def stream : Measure Bath := Measure.infinitePi fun _ : ℕ => normal.prod normal

instance stream_prob : IsProbabilityMeasure stream := by unfold stream; infer_instance

theorem fresh : ((normal.prod normal).prod stream).map join = stream := by
  unfold stream
  apply Measure.eq_infinitePi
  intro s t ht
  let u := s.preimage Nat.succ Nat.succ_injective.injOn
  have hu (i : ℕ) : i ∈ u ↔ i+1 ∈ s := Finset.mem_preimage
  have he : u.image Nat.succ = s.erase 0 := by
    ext i
    cases i <;> simp [hu]
  have hv : join ⁻¹' (Set.pi (↑s) t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ
        (Set.pi (↑u) fun i => t (i+1)) := by
    ext p
    change (∀ i ∈ s, join p i ∈ t i) ↔
      p.1 ∈ (if 0 ∈ s then t 0 else Set.univ) ∧ ∀ i ∈ u, p.2 i ∈ t (i+1)
    constructor
    · intro h
      refine ⟨?_,fun i hi => h (i+1) ((hu i).mp hi)⟩
      split
      · exact h _ ‹0 ∈ s›
      · exact mem_univ _
    · rintro ⟨h,k⟩ (_|i) hi
      · rw [if_pos hi] at h
        exact h
      · exact k i ((hu i).mpr hi)
  rw [Measure.map_apply join_meas (MeasurableSet.pi (Finset.countable_toSet s)
    (fun i _ => ht i)), hv, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i _ => ht _)]
  have ht' := Finset.prod_image (s := u) (f := fun i => (normal.prod normal) (t i))
    Nat.succ_injective.injOn
  rw [he] at ht'
  rw [← ht']
  split
  · exact Finset.mul_prod_erase s (fun i => (normal.prod normal) (t i)) ‹0 ∈ s›
  · rw [Finset.erase_eq_of_notMem ‹0 ∉ s›, measure_univ, one_mul]

def truncate : ℕ → Bath → Bath
  | 0, _ => 0
  | n+1, ω => push (ω 0) (truncate n (rest ω))

@[fun_prop] theorem truncate_meas (n : ℕ) : Measurable (truncate n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact push_meas (measurable_pi_apply 0) (ih.comp rest_meas)

theorem truncate_stream (n : ℕ) : stream.map (truncate n) = bath n := by
  induction n with
  | zero =>
    change stream.map (fun _ => 0) = _
    simp [bath]
  | succ n ih =>
    rw [← fresh, Measure.map_map (truncate_meas ..) join_meas,
      show truncate (n+1) ∘ join = join ∘ Prod.map id (truncate n) from rfl,
      ← Measure.map_map join_meas (measurable_id.prodMap (truncate_meas _)),
      ← Measure.map_prod_map _ _ measurable_id (truncate_meas _), Measure.map_id, ih, bath]


variable (M : Scheme) (s : ℕ → ℝ × ℝ) (i : ℕ) (q v : ℝ)
namespace Scheme

def path (ω : Bath) (n : ℕ) := M.trajectory (segment s i (n+1)) i q v ω n

theorem path_cons (ω : Bath) :
    M.path s i q v ω =
    let w₀ := v + M.f i q
    let t := M.a*w₀ + M.σ*(ω 0).1
    let p := q + (s i).1*M.b i*w₀ + M.b i*t +
      M.b i*M.σ*Real.sqrt (s i).2*(ω 0).2
    push p (M.path s (i+1) p (t+M.g i p) (rest ω)) := by
  funext n
  cases n <;> rfl

theorem cut_path (ω : Bath) (n : ℕ) :
    cut n (M.path s i q v ω) = M.trajectory (segment s i n) i q v (truncate n ω) := by
  induction n generalizing i q v ω with
  | zero => funext j; simp [cut, segment, trajectory]
  | succ n ih =>
    have hcut (p : ℝ) (y : Record) : cut (n+1) (push p y) = push p (cut n y) := by
      funext j
      cases j <;> simp [cut,push]
    rw [M.path_cons, hcut, ih]
    rfl

theorem trajectory_meas (xs : Schedule) : Measurable (M.trajectory xs i q v) := by
  have he : M.trajectory xs i q v =
      M.restore xs i q (M.f i q) ∘ read M.a xs (v/M.σ) := by
    funext ω
    exact M.physical xs i q v (v/M.σ) _ ω (by rw [mul_div_cancel₀ _ M.σpos.ne'])
  rw [he]
  exact (M.restore_meas xs i measurable_const measurable_const measurable_id).comp (read_meas ..)


@[fun_prop] theorem path_meas : Measurable (M.path s i q v) :=
  measurable_pi_lambda _ fun n =>
    (measurable_pi_apply n).comp (M.trajectory_meas i q v (segment s i (n+1)))

def full (d : ℝ) : Measure Record := stream.map (M.path s 0 q (M.σ*d))

instance full_prob (d : ℝ) : IsProbabilityMeasure (M.full s q d) :=
  Measure.isProbabilityMeasure_map (M.path_meas ..).aemeasurable

theorem marginal (d : ℝ) (n : ℕ) :
    (M.full s q d).map (cut n) = M.positions (segment s 0 n) q d := by
  have hlen : ∀ i, (segment s i n).length = n := by
    induction n with
    | zero => intro i; rfl
    | succ n ih => intro i; simp [segment, ih]
  rw [full, Measure.map_map (cut_meas _) (M.path_meas ..), positions, hlen,
    ← truncate_stream, Measure.map_map (M.trajectory_meas ..) (truncate_meas _)]
  exact congrArg (fun f => stream.map f) (funext fun ω => M.cut_path s 0 q (M.σ*d) ω n)


def matchFirst (u d : ℝ) :=
  Prod.map (translate M.a ((s 0).1 / Real.sqrt (s 0).2) (u-d)) (id : Bath → Bath)

theorem match_path (he : 0 < (s 0).2) (u d : ℝ) :
    M.path s 0 q (M.σ*u) ∘ join =
    (M.path s 0 q (M.σ*d) ∘ join) ∘ M.matchFirst s u d := by
  funext p
  simp only [Function.comp_apply, M.path_cons s 0, matchFirst, Prod.map, join,
    translate, push, id_eq]
  have hrest (x : ℝ × ℝ) (y : Bath) : rest (push x y) = y := rfl
  rw [hrest, hrest]
  have hp := Real.sqrt_pos.mpr he
  have ht : M.a * (M.σ * d + M.f 0 q) + M.σ * (M.a*(u-d)+p.1.1) =
      M.a * (M.σ * u + M.f 0 q) + M.σ * p.1.1 := by ring
  rw [ht]
  congr 1
  · field_simp
    ring
  · congr 1
    · field_simp
      ring
    · congr 2
      field_simp
      ring

theorem full_ac (he : 0 < (s 0).2) (u d : ℝ) : M.full s q u ≪ M.full s q d := by
  have hm : Measurable (M.matchFirst s u d) :=
    (translate_meas ..).prodMap measurable_id
  have ha : ((normal.prod normal).prod stream).map (M.matchFirst s u d) ≪
      (normal.prod normal).prod stream := by
    rw [matchFirst, ← Measure.map_prod_map _ _ (translate_meas ..) measurable_id,
      Measure.map_id, pair_shift]
    exact (withDensity_absolutelyContinuous ..).prod Measure.AbsolutelyContinuous.rfl
  rw [full, full, ← fresh, Measure.map_map (M.path_meas ..) join_meas,
    Measure.map_map (M.path_meas ..) join_meas, M.match_path s q he u d,
    ← Measure.map_map ((M.path_meas ..).comp join_meas) hm]
  exact ha.map ((M.path_meas ..).comp join_meas)


theorem infinite {J : ℝ} (hs : ∀ i, 0 ≤ (s i).2) (he : 0 < (s 0).2)
    (hj : Tendsto (fun n => precision M.a (segment s 0 n)) atTop (𝓝 J)) :
    GaussianExperiment (M.full s q) (terminal (M.full s q) J) J := by
  have h : prefixes (M.full s q) (fun n => M.statistic (segment s 0 n) q)
      (fun n => precision M.a (segment s 0 n)) := by
    intro n
    simp only [M.marginal]
    exact M.forced (segment_valid hs 0 n) q
  exact h.experiment hj (fun d => M.full_ac s q he d 0) (M.full_ac s q he 0 1)

theorem infinite_ceiling (hs : ∀ i, 0 ≤ (s i).2) (he : 0 < (s 0).2) :
    ∃ J ≤ M.a^2+(s 0).1^2/(s 0).2, GaussianExperiment (M.full s q)
      (terminal (M.full s q) J) J := by
  obtain ⟨J,hb,hj⟩ := (backward M q 0 hs).2.2 he
  simp only [M.information_eq (segment_valid hs _ _)] at hj
  exact ⟨J,hb,M.infinite s q hs he hj⟩

end Scheme
end TetraStereo.Engine.RingSaddle.Launch
