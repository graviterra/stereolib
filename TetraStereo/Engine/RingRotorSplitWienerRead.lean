import TetraStereo.Engine.RingRotorSplitWienerMatch

/-!
# A measurable countable representation of the earlier extremum

We evaluate first range times only at deterministic rational levels,
approaching the last turn from below. A right limit could include an
additional physical delay.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ}

theorem Process.a_turn (H : Process μ ℱ B) :
    ∀ᵐ ω ∂μ, ∃ q ∈ Ioo (0:ℝ) 1, ω ∈ after B q := by
  rw [ae_iff]
  let D := {ω | ¬ ∃ q ∈ Ioo (0:ℝ) 1, ω ∈ after B q}
  by_contra hn
  have hp : 0 < μ.real D :=
    lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hn).symm
  obtain ⟨q,hq,hu⟩ := exists_between (lt_min hp zero_lt_one)
  have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨hq,(lt_min_iff.mp hu).2⟩
  have hs : D ⊆ (after B q)ᶜ := fun _ hw h => hw ⟨q,hq',h⟩
  have hm := measureReal_mono (μ := μ) hs
  have he := H.after_mass hq' (E := univ) MeasurableSet.univ
  rw [inter_univ,probReal_univ,mul_one] at he
  rw [measureReal_compl (H.after_meas hq'),probReal_univ,he] at hm
  linarith [(lt_min_iff.mp hu).1]

theorem Process.greatest (H : Process μ ℱ B) :
    ∀ᵐ ω ∂μ, ∃ r, IsGreatest (Extrema.turns (track B ω) 0 1) r := by
  filter_upwards [H.path,H.a_turn,H.after_iff] with ω hw he ha
  obtain ⟨q,hq,h⟩ := he
  obtain ⟨r,hr,hs⟩ := (ha q hq).mp h
  exact hw.last_of_nonempty ⟨r,⟨hq.1.le.trans hr.1,hr.2⟩,hs⟩

abbrev Levels := {q : ℚ // (q:ℝ) ∈ Ioo (0:ℝ) 1}

theorem enum_exists : ∃ v : ℕ → Levels, Function.Surjective v := by
  letI : Nonempty Levels := ⟨⟨1/2,by norm_num⟩⟩
  exact exists_surjective_nat _

def cutLevel (n : ℕ) : ℝ := ((enum_exists.choose n).val : ℝ)
theorem level_mem (n : ℕ) : cutLevel n ∈ Ioo (0:ℝ) 1 := (enum_exists.choose n).property

theorem level_near {f : ℝ → ℝ} (hp : Extrema.Path f) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1)
    {u : ℝ} (hu : u < Extrema.hit f r) :
    ∃ n, cutLevel n < r ∧ u < Extrema.hit f (cutLevel n) := by
  have ht := (hp.hit_left hr.1).eventually (lt_mem_nhds hu)
  obtain ⟨s,hs,hlt⟩ := (ht.and (self_mem_nhdsWithin (s := Iio r))).exists
  obtain ⟨q,hq,hqr⟩ := exists_rat_btwn (max_lt (show s < r from hlt) hr.1)
  let z : Levels := ⟨q,(max_lt_iff.mp hq).2,hqr.trans_le hr.2⟩
  obtain ⟨n,hn⟩ := enum_exists.choose_spec z
  exact ⟨n,by simpa [cutLevel,hn,z] using hqr,by
    have ht' := hs.trans_le (hp.hit_mono (max_lt_iff.mp hq).1.le)
    simpa [cutLevel,hn,z] using ht'⟩


def unitEarlier (B : ℝ → Ω → ℝ) (ω : Ω) := Extrema.early (track B ω) 1

def sampleEarly (B : ℝ → Ω → ℝ) (ω : Ω) :=
  ⨆ n, (after B (cutLevel n)).indicator (time B (cutLevel n)) ω

def sampleIndependent (B : ℝ → Ω → ℝ) (p : ℝ × Ω) :=
  ⨆ n, {z : ℝ × Ω | z.1 ∈ Ioc (cutLevel n) 1}.indicator
    (fun z => time B (cutLevel n) z.2) p

theorem Process.sampleEarly_meas (H : Process μ ℱ B) : Measurable (sampleEarly B) :=
  Measurable.iSup fun n => (H.time_meas _).indicator (H.after_meas (level_mem n))

omit [IsProbabilityMeasure μ] in
theorem Process.sampleIndependent_meas (H : Process μ ℱ B) : Measurable (sampleIndependent B) :=
  Measurable.iSup fun n => ((H.time_meas (cutLevel n)).comp measurable_snd).indicator
    (measurableSet_Ioc.preimage measurable_fst)

theorem Process.read_early (H : Process μ ℱ B) :
    ∀ᵐ ω ∂μ, sampleEarly B ω = unitEarlier B ω ∧ 0 ≤ unitEarlier B ω := by
  filter_upwards [H.path,H.greatest,H.after_iff] with ω hp he hh
  obtain ⟨r,hr⟩ := he
  have hm : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1.2.1,hr.1.1.2.le⟩
  rw [unitEarlier,(hp.last_turn hr).1]
  have hub (n : ℕ) : (after B (cutLevel n)).indicator (time B (cutLevel n)) ω ≤
      Extrema.hit (track B ω) r := by
    rw [indicator]
    split
    · next hw =>
      obtain ⟨s,hs,ht⟩ := (hh _ (level_mem n)).mp hw
      exact hp.hit_mono (hs.1.trans (hr.2 ⟨⟨ht.1.le,hs.2⟩,ht⟩))
    · exact hp.hit_nonneg _
  refine ⟨le_antisymm (ciSup_le hub) ?_,hp.hit_nonneg _⟩
  by_contra! hx
  obtain ⟨n,hn,hx'⟩ := level_near hp hm hx
  have hw : ω ∈ after B (cutLevel n) := (hh _ (level_mem n)).mpr
    ⟨r,⟨hn.le,hr.1.1.2⟩,hr.1.2⟩
  have hb : (after B (cutLevel n)).indicator (time B (cutLevel n)) ω ≤ sampleEarly B ω :=
    le_ciSup ⟨_,forall_mem_range.mpr hub⟩ n
  rw [indicator_of_mem hw] at hb
  exact hx'.not_ge hb

omit m in
theorem read_independent {ω : Ω}
    (hp : Extrema.Path (track B ω)) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    sampleIndependent B (r,ω) = time B r ω := by
  let f (n : ℕ) := {p : ℝ × Ω | p.1 ∈ Ioc (cutLevel n) 1}.indicator
    (fun p => time B (cutLevel n) p.2) (r,ω)
  have hub (n : ℕ) : f n ≤ time B r ω := by
    unfold f
    rw [indicator]
    split
    · next hw => exact hp.hit_mono hw.1.le
    · exact hp.hit_nonneg _
  apply le_antisymm (ciSup_le hub)
  by_contra! hx
  obtain ⟨n,hn,hx'⟩ := level_near hp hr hx
  have hb : f n ≤ sampleIndependent B (r,ω) :=
    le_ciSup ⟨_,forall_mem_range.mpr hub⟩ n
  unfold f at hb
  rw [indicator_of_mem (show (r,ω) ∈ {p : ℝ × Ω | p.1 ∈ Ioc (cutLevel n) 1} from
    ⟨hn,hr.2⟩)] at hb
  exact hx'.not_ge hb

assert_kernel_only Process.read_early
end TetraStereo.Engine.RingSaddle.Wiener
