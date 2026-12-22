import TetraStereo.Engine.RingRotorSplitStream
import TetraStereo.Engine.RingRotorSplitAnalyticThermal

/-! # Physical observations with time-dependent thermostats
At step i, sigma i is the incoming velocity unit. The thermostat innovation
has scale sigma (i+1). The initial unit is one. The tail of a finite record
is padded by zeros. The triangular bijection passes through any padding.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle
open Launch MeasureTheory ProbabilityTheory Inverse

structure Dynamics extends Physical where
  b : ℕ → ℝ
  f : ℕ → ℝ → ℝ
  g : ℕ → ℝ → ℝ
  bpos : ∀ i, 0 < b i
  fmeas : ∀ i, Measurable (f i)
  gmeas : ∀ i, Measurable (g i)

namespace Dynamics

variable (M : Dynamics) (x : ℝ)

def trajectory : ℕ → ℕ → ℝ → ℝ → Bath → Record
  | 0, _, _, _, _ => 0
  | n+1, i, q, v, ω =>
    let w := v + M.f i q
    let t := M.damping i * w + M.sigma (i+1)*(ω 0).1
    let p := q + M.r i*M.b i*w + M.b i*t + M.b i*M.sigma (i+1)*Real.sqrt x*(ω 0).2
    push p (trajectory n (i+1) p (t+M.g i p) (rest ω))

def kick (i : ℕ) (c p : ℝ) := M.damping i*c + M.g i p + M.f (i+1) p

def restore : ℕ → ℕ → ℝ → ℝ → Record → Record
  | 0, _, _, _, y => y
  | n+1, i, q, c, y =>
    let p := q + M.b i * (M.sigma (i+1)*y 0 + (M.r i+M.damping i)*c)
    push p (restore n (i+1) p (M.kick i c p) (rest y))

def adjust : ℕ → ℕ → ℝ → ℝ → Record → Record
  | 0, _, _, _, y => y
  | n+1, i, q, c, y =>
    push (((y 0-q)/M.b i - (M.r i+M.damping i)*c)/M.sigma (i+1))
      (adjust n (i+1) (y 0) (M.kick i c (y 0)) (rest y))

variable {A : Type} [MeasurableSpace A]

@[fun_prop] theorem kick_meas {i : ℕ} {c p : A → ℝ} (hc : Measurable c) (hp : Measurable p) :
    Measurable (fun t => M.kick i (c t) (p t)) :=
  (((measurable_const.mul hc).add ((M.gmeas i).comp hp)).add ((M.fmeas (i+1)).comp hp))

theorem restore_meas (n i : ℕ) {q c : A → ℝ} {y : A → Record}
    (hq : Measurable q) (hc : Measurable c) (hy : Measurable y) :
    Measurable (fun t => M.restore n i (q t) (c t) (y t)) := by
  induction n generalizing i q c y with
  | zero => exact hy
  | succ n ih =>
    simp only [restore]
    apply push_meas
    · fun_prop
    · apply ih <;> fun_prop

theorem adjust_meas (n i : ℕ) {q c : A → ℝ} {y : A → Record}
    (hq : Measurable q) (hc : Measurable c) (hy : Measurable y) :
    Measurable (fun t => M.adjust n i (q t) (c t) (y t)) := by
  induction n generalizing i q c y with
  | zero => exact hy
  | succ n ih =>
    simp only [adjust]
    apply push_meas
    · fun_prop
    · apply ih <;> fun_prop


theorem inverse (n i : ℕ) (q c : ℝ) (y : Record) :
    M.adjust n i q c (M.restore n i q c y) = y := by
  induction n generalizing i q c y with
  | zero => rfl
  | succ n ih =>
    have hrest (b : ℝ) (s : Record) : rest (push b s) = s := rfl
    simp only [restore, adjust, hrest, push, ih]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (M.bpos i).ne',
      add_sub_cancel_right, mul_div_cancel_left₀ _ (M.hs (i+1)).ne']
    funext k
    cases k <;> rfl

theorem trajectory_joint (n i : ℕ) {q v : A → ℝ} {y : A → Bath}
    (hq : Measurable q) (hv : Measurable v) (hy : Measurable y) :
    Measurable (fun t => M.trajectory x n i (q t) (v t) (y t)) := by
  induction n generalizing i q v y with
  | zero => exact measurable_const
  | succ n ih =>
    have hf := M.fmeas i
    have hg := M.gmeas i
    simp only [trajectory]
    apply push_meas
    · fun_prop
    · apply ih <;> fun_prop

theorem trajectory_meas (n i : ℕ) (q v : ℝ) :
    Measurable (M.trajectory x n i q v) :=
  M.trajectory_joint x n i measurable_const measurable_const measurable_id

variable (i : ℕ) (q v : ℝ)

def path (ω : Bath) (n : ℕ) := M.trajectory x (n+1) i q v ω n

theorem path_cons (ω : Bath) :
    M.path x i q v ω =
    let w₀ := v + M.f i q
    let t := M.damping i*w₀ + M.sigma (i+1)*(ω 0).1
    let p := q + M.r i*M.b i*w₀ + M.b i*t +
      M.b i*M.sigma (i+1)*Real.sqrt x*(ω 0).2
    push p (M.path x (i+1) p (t+M.g i p) (rest ω)) := by
  funext n
  cases n <;> rfl

theorem cut_path (ω : Bath) (n : ℕ) :
    cut n (M.path x i q v ω) = M.trajectory x n i q v (truncate n ω) := by
  induction n generalizing i q v ω with
  | zero => funext j; simp [cut, trajectory]
  | succ n ih =>
    have hcut (p : ℝ) (y : Record) : cut (n+1) (push p y) = push p (cut n y) := by
      funext j
      cases j <;> simp [cut,push]
    rw [M.path_cons, hcut, ih]
    rfl


@[fun_prop] theorem path_meas : Measurable (M.path x i q v) :=
  measurable_pi_lambda _ fun n =>
    (measurable_pi_apply n).comp (M.trajectory_meas x (n+1) i q v)

def full (d : ℝ) : Measure Record := stream.map (M.path x 0 q d)

instance full_prob (d : ℝ) : IsProbabilityMeasure (M.full x q d) :=
  Measure.isProbabilityMeasure_map (M.path_meas ..).aemeasurable


def finite (n : ℕ) (d : ℝ) := (bath n).map (M.trajectory x n 0 q d)

theorem marginal (d : ℝ) (n : ℕ) :
    (M.full x q d).map (cut n) = M.finite x q n d := by
  rw [full, Measure.map_map (cut_meas _) (M.path_meas ..), finite,
    ← truncate_stream, Measure.map_map (M.trajectory_meas ..) (truncate_meas _)]
  exact congrArg (fun f => stream.map f) (funext fun ω => M.cut_path x 0 q d ω n)

def matchFirst (u d : ℝ) :=
  Prod.map (translate (M.damping 0 / M.sigma 1) (M.r 0 / (M.sigma 1 * Real.sqrt x))
    (u-d)) (id : Bath → Bath)

theorem match_path (hx : 0 < x) (u d : ℝ) :
    M.path x 0 q u ∘ join =
    (M.path x 0 q d ∘ join) ∘ M.matchFirst x u d := by
  funext p
  simp only [Function.comp_apply, M.path_cons x 0, matchFirst, Prod.map, join,
    translate, push, id_eq, zero_add]
  have hrest (y : ℝ × ℝ) (z : Bath) : rest (push y z) = z := rfl
  rw [hrest, hrest]
  have hp := Real.sqrt_pos.mpr hx
  have hs := M.hs 1
  have ht : M.damping 0 * (d + M.f 0 q) + M.sigma 1 * (M.damping 0/M.sigma 1*(u-d)+p.1.1) =
      M.damping 0 * (u + M.f 0 q) + M.sigma 1 * p.1.1 := by field_simp; ring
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

theorem full_ac (he : 0 < x) (u d : ℝ) : M.full x q u ≪ M.full x q d := by
  have hm : Measurable (M.matchFirst x u d) :=
    (translate_meas ..).prodMap measurable_id
  have ha : ((normal.prod normal).prod stream).map (M.matchFirst x u d) ≪
      (normal.prod normal).prod stream := by
    rw [matchFirst, ← Measure.map_prod_map _ _ (translate_meas ..) measurable_id,
      Measure.map_id, pair_shift]
    exact (withDensity_absolutelyContinuous ..).prod Measure.AbsolutelyContinuous.rfl
  rw [full, full, ← fresh, Measure.map_map (M.path_meas ..) join_meas,
    Measure.map_map (M.path_meas ..) join_meas, M.match_path x q he u d,
    ← Measure.map_map ((M.path_meas ..).comp join_meas) hm]
  exact ha.map ((M.path_meas ..).comp join_meas)

end Dynamics
end TetraStereo.Engine.RingSaddle
