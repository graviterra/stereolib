import TetraStereo.Engine.RingRotorSplitStorageZero

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} (S : Schedule ι) (u : Phase ι) (E : Finset ℕ)

abbrev Visible (S : Schedule ι) := {i // S.visible i} → ℝ

def observe (w : Kicks ι) := trace S u (cut E) (mask E w)

lemma observe_meas (hm : S.Regular) :
    Measurable (fun x : Phase ι × Kicks ι => observe S x.1 E x.2) := by
  have h : Measurable (mask (ι := ι) E) := by
    refine measurable_pi_lambda _ fun i => ?_
    unfold mask
    split <;> fun_prop
  exact (trace_meas S hm (cut E)).comp (measurable_fst.prodMk (h.comp measurable_snd))

def splice (v : Phase ι) (t : ι × ℕ) := if t.2 < cut E then 0 else S.shift u v t

lemma same (v : Phase ι) (w : Kicks ι) :
    observe S u E w = observe S v E (splice S u E v + w) := by
  let z := feed S u (cut E) (mask E w)
  have hi : pack S v (cut E) (S.shift u v + z) = mask E (splice S u E v + w) := by
    funext t
    by_cases h : t.2 < cut E
    · have hh : S.positions u z t.2 t.1 = mask E w t := by
        exact congrFun (trace_head S u (cut E) (mask E w) h) t.1
      rw [pack,if_pos h, ← S.replay u v z,hh]
      simp [mask,splice,h]
    · have hn : t.2 ∉ E := fun hh => h (Nat.lt_of_succ_lt (before_cut hh))
      simp [pack,mask,h,hn,z,feed,splice]
  change S.positions u z = trace S v (cut E) (mask E (splice S u E v + w))
  rw [← hi,trace_pack,S.replay u v z]

theorem same_ac [Finite ι] (hm : S.Regular) (v : Phase ι) (h : S.kept u = S.kept v) :
    (white (ι × ℕ)).map (observe S u E) ≪ (white (ι × ℕ)).map (observe S v E) := by
  have hs := (S.dichotomy u v hm).1.mp ((S.kept_iff u v hm).1.mpr h)
  obtain ⟨B,hB⟩ := bounded_iff.mpr hs
  have hF : Measurable (observe S v E) :=
    (observe_meas S E hm).comp (measurable_const.prodMk measurable_id)
  apply dominates
  intro A hA
  refine transfer hF (same S u E v) (B := B) (fun I => ?_) hA
  refine le_trans (Finset.sum_le_sum ?_) (hB I)
  intro t _
  unfold splice
  split
  · simp [sq_nonneg]
  · exact le_rfl

lemma one (hm : S.Regular) (i : {i // S.visible i}) :
    ∃ D : Record ι → ℝ, Measurable D ∧
      ∀ᵐ w ∂white (ι × ℕ), ∀ v, D (observe S v E w) = S.kept v i := by
  let j := fun n : ℕ => (i.1,n + cut E + 1)
  have hj : Function.Injective j := by
    intro k n h
    have he : k + cut E + 1 = n + cut E + 1 := congrArg Prod.snd h
    omega
  have hs : ¬ Summable (fun n => (S.exposure i (n + cut E)) ^ 2) :=
    fun h => i.2 ((summable_nat_add_iff (cut E)).mp h)
  obtain ⟨L,hL,ha⟩ := amplitude j (fun n => S.exposure i (n + cut E)) hj hs
  let r : Phase ι := 0
  refine ⟨fun q => S.kept r i - S.b 0 * L (S.read r q),
    measurable_const.sub (measurable_const.mul (hL.comp (S.measurable_read r hm))), ?_⟩
  filter_upwards [ha] with w hw
  intro v
  unfold observe trace
  rw [S.replay v r, S.recover r]
  rw [hw (-(S.delta v r i / S.b 0)) _ fun k => by
    have ht : ¬ k + cut E + 1 < cut E := by omega
    have hu : k + cut E + 1 ∉ E := fun h => ht (Nat.lt_of_succ_lt (before_cut h))
    simp only [Pi.add_apply, j, S.shift_tail,feed,if_neg ht,mask,if_neg hu],
    S.delta_eq v r i]
  have hb := S.hb 0
  field_simp
  ring

theorem read_visible [Countable ι] (hm : S.Regular) :
    ∃ D : Record ι → Visible S, Measurable D ∧
      ∀ᵐ w ∂white (ι × ℕ), ∀ v, D (observe S v E w) = S.kept v := by
  choose f hf ha using one S E hm
  refine ⟨fun q i => f i q,measurable_pi_lambda _ hf,?_⟩
  filter_upwards [ae_all_iff.mpr ha] with w hw
  exact fun v => funext fun i => hw i v

assert_kernel_only same_ac
assert_kernel_only read_visible
end TetraStereo.Engine.RingSaddle.Split.Storage
