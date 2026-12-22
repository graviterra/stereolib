import TetraStereo.Engine.RingRotorSplitStoragePrefix

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} (S : Schedule ι) (u : Phase ι)

def unpack (w : Kicks ι) (n : ℕ) (i : ι) := w (i,n)

def feed (m : ℕ) (w : Kicks ι) (t : ι × ℕ) :=
  if t.2 < m then S.read u (unpack w) t else w t

def trace (m : ℕ) (w : Kicks ι) := S.positions u (feed S u m w)

lemma trace_meas (hm : S.Regular) (m : ℕ) :
    Measurable (fun x : Phase ι × Kicks ι => trace S x.1 m x.2) := by
  have hu (n : ℕ) : Measurable (fun x : Phase ι × Kicks ι =>
      S.rewind x.1 (unpack x.2) n) := by
    induction n with
    | zero => exact measurable_fst
    | succ n ih =>
      have hb := hm.1 n
      have ha := hm.2 n
      have hq : Measurable (fun x : Phase ι × Kicks ι => unpack x.2 n) := by
        unfold unpack
        fun_prop
      simp only [Schedule.rewind, Schedule.speed]
      exact hq.prodMk (measurable_pi_lambda _ fun i => by fun_prop)
  have hF : Measurable (fun x : Phase ι × Kicks ι => feed S x.1 m x.2) := by
    refine measurable_pi_lambda _ fun i => ?_
    have h₁ := hu i.2
    have h₂ := hu (i.2+1)
    have hb := hm.1 i.2
    have ha := hm.2 i.2
    have hq : Measurable (fun x : Phase ι × Kicks ι => unpack x.2 i.2) := by
      unfold unpack
      fun_prop
    simp only [feed,Schedule.read,Schedule.speed]
    split <;> fun_prop
  exact (S.measurable_traces hm).comp (measurable_fst.prodMk hF)

lemma feed_orbit (m : ℕ) (w : Kicks ι) {n : ℕ} (h : n ≤ m) :
    S.orbit u (feed S u m w) n = S.rewind u (unpack w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Schedule.orbit,ih (by omega)]
    let z := S.rewind u (unpack w) n
    let q := unpack w n
    let v := fun i => (q i - z.1 i - S.a n * S.speed n z i) / S.b n
    have hv : (fun i => S.decay i n * S.speed n z i + S.noise i n * feed S u m w (i,n)) = v := by
      funext i
      simp only [feed,if_pos (show n < m from h), Schedule.read,Schedule.rewind,v,q,z]
      have he := S.hn i n
      have hb := S.hb n
      field_simp
      ring
    have hq : (fun i => z.1 i + S.a n * S.speed n z i + S.b n * v i) = q := by
      funext i
      have hb := S.hb n
      unfold v
      field_simp
      ring
    change S.step n z (fun i => feed S u m w (i,n)) = (q,fun i => v i + S.after n q i)
    unfold Schedule.step
    simp only [show ∀ i, S.decay i n * S.speed n z i + S.noise i n * feed S u m w (i,n) =
      v i from fun i => congrFun hv i,hq]

lemma trace_head (m : ℕ) (w : Kicks ι) {n : ℕ} (h : n < m) :
    trace S u m w n = unpack w n := by
  unfold trace Schedule.positions
  rw [feed_orbit S u m w h]
  rfl

lemma pack_trace (m : ℕ) (w : Kicks ι) : pack S u m (feed S u m w) = w := by
  funext t
  by_cases h : t.2 < m
  · exact (if_pos h).trans (congrFun (trace_head S u m w h) t.1)
  · simp [pack,feed,h]

lemma trace_pack (m : ℕ) (w : Kicks ι) : trace S u m (pack S u m w) = S.positions u w := by
  suffices he : feed S u m (pack S u m w) = w by rw [trace,he]
  have hq (n : ℕ) (hn : n < m) : unpack (pack S u m w) n = S.positions u w n := by
    ext i
    simp [pack,unpack,hn]
  have hr (n : ℕ) (hn : n ≤ m) :
      S.rewind u (unpack (pack S u m w)) n = S.rewind u (S.positions u w) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Schedule.rewind,ih (by omega),hq n hn]; rfl
  funext t
  by_cases h : t.2 < m
  · rw [feed,if_pos h,← congrFun (S.recover u w) t]
    simp only [Schedule.read,hr _ h.le,hr _ h,hq _ h]
  · simp [feed,pack,h]

assert_kernel_only trace_meas
assert_kernel_only trace_head
assert_kernel_only trace_pack
end TetraStereo.Engine.RingSaddle.Split.Storage
