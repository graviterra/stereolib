import TetraStereo.Engine.RingRotorSplitExtremaCylinderWeight
import TetraStereo.Engine.RingRotorSplitPoissonMeshIncrement

/-!
# The joint transform through a deterministic split of the range interval

The earlier observation may depend on the entire stopped history, not
only on the earlier signs. Preserving its sign tests after multiplying
by the subsequent discount is the extra assertion needed for joint laws.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {B : ℝ → Ω → ℝ} {q c d C k y z : ℝ} {X Y : Ω → ℝ} {E : Set Ω}
  [IsProbabilityMeasure μ]

theorem Process.increment_mul_int (P : Process μ ℱ B) (hqc : q ≤ c) (k : ℝ)
    (hX : Integrable X μ) : Integrable (X * increment B k q c) μ := by
  refine hX.mul_bdd (P.increment_int hqc k).aestronglyMeasurable (c := 1) ?_
  filter_upwards [P.path] with ω hw
  have hx : time B q ω ≤ time B c ω := hw.hit_mono hqc
  rw [increment,Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)) (by norm_num))

theorem Process.weighted_increment (P : Process μ ℱ B) (hqc : q ≤ c)
    (hc : 0 < c) (hd : c < d) (hk : 0 < k) (he : MeasurableSet[P.history c] E)
    (hy : y = -1 ∨ y = 1) (hz : z = -1 ∨ z = 1)
    (hx : ∀ ω ∈ E, orientation B c ω = y)
    (hX : Integrable X μ) (hmX : Measurable[P.history q] X) :
    (∫ ω in E ∩ {ω | orientation B d ω = z}, (X * increment B k q d) ω ∂μ) =
      ((cosh (k*c/2) / cosh (k*d/2))^2 +
        y*z*(sinh (k*c/2) / sinh (k*d/2))^2)/2 *
        (∫ ω in E, (X * increment B k q c) ω ∂μ) := by
  let D := {ω | orientation B d ω = z}
  let K := ((cosh (k*c/2) / cosh (k*d/2))^2 + y*z*(sinh (k*c/2) / sinh (k*d/2))^2)/2
  have hD : MeasurableSet D := measurableSet_eq_fun
    ((P.observed d).mono (P.history_sub d) le_rfl) measurable_const
  have hE := P.history_sub c _ he
  let F := (E ∩ D).indicator (increment B k q d)
  let G := E.indicator (fun ω => K * increment B k q c ω)
  have hf : Integrable F μ := (P.increment_int (hqc.trans hd.le) k).indicator (hE.inter hD)
  have hg : Integrable G μ := ((P.increment_int hqc k).const_mul K).indicator hE
  have ht (a : ℝ) (ha : a ≤ c) : Measurable[P.history c] (time B a) :=
    fun _ h => P.history_mono ha _ ⟨P.time_meas a h,(P.range_stop a).seen.known (P.range_stop a) h⟩
  have hm : Measurable[P.history c] G :=
    (measurable_const.mul ((((ht c le_rfl).sub (ht q hqc)).mul measurable_const).div_const
      _).neg.exp).indicator he
  have hXF : X * F = (E ∩ D).indicator (X * increment B k q d) := by
    funext ω
    by_cases hω : ω ∈ E ∩ D <;> simp [F,hω]
  have hXG : X * G = E.indicator (fun ω => K * (X * increment B k q c) ω) := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [G,hω]
    ring
  have hi : Integrable (X * F) μ := hXF.symm ▸
    (P.increment_mul_int (hqc.trans hd.le) k hX).indicator (hE.inter hD)
  have ha : ∀ S, MeasurableSet[P.history c] S →
      (∫ ω in S, F ω ∂μ) = ∫ ω in S, G ω ∂μ := by
    intro S hs
    unfold F G
    rw [setIntegral_indicator hE,setIntegral_indicator (hE.inter hD),integral_const_mul,
      ← inter_assoc]
    exact P.increment_step hqc hc hd hk (hs.inter he) hy hz (fun ω hω => hx ω hω.2)
  have hh := P.weighted_event_test (hmX.mono (P.history_mono hqc) le_rfl) hf hg hm hi ha
  rw [hXF,hXG,integral_indicator (hE.inter hD),integral_indicator hE,integral_const_mul] at hh
  exact hh

omit [IsProbabilityMeasure μ] in
private theorem forget (hX : Integrable X μ) (hY : Integrable Y μ)
    (P : Process μ ℱ B) (s : Finset ℝ) (x : ℝ)
    (h : ∀ v, (∫ ω in cylinder B (insert x s) v, X ω ∂μ) =
      ∫ ω in cylinder B (insert x s) v, Y ω ∂μ) (v : ℝ → ℝ) :
    (∫ ω in cylinder B s v, X ω ∂μ) = ∫ ω in cylinder B s v, Y ω ∂μ := by
  by_cases hx : x ∈ s
  · simpa only [Finset.insert_eq_of_mem hx] using h v
  let S := {ω | orientation B x ω = 1}
  have hs : MeasurableSet S := measurableSet_eq_fun
    ((P.observed x).mono (P.history_sub x) le_rfl) measurable_const
  have ha (a : ℝ) : cylinder B (insert x s) (Function.update v x a) =
      cylinder B s v ∩ {ω | orientation B x ω = a} := by
    ext ω
    have hu (i : ℝ) (hi : i ∈ s) : Function.update v x a i = v i :=
      Function.update_of_ne (show i ≠ x by rintro rfl; exact hx hi) _ _
    constructor
    · exact fun hw => ⟨fun i hi => (hw i (Finset.mem_insert_of_mem hi)).trans (hu i hi),
        by simpa using hw x (Finset.mem_insert_self x s)⟩
    · intro hw i hi
      rcases Finset.mem_insert.mp hi with rfl|hh
      · rw [Function.update_self]; exact hw.2
      · exact (hw.1 i hh).trans (hu i hh).symm
  have hn : cylinder B s v \ S = cylinder B s v ∩ {ω | orientation B x ω = -1} := by
    ext ω
    rcases sign_cases B x ω with hh|hh <;> norm_num [S,hh]
  rw [← integral_inter_add_diff hs hX.integrableOn,← integral_inter_add_diff hs hY.integrableOn,
    hn,← ha (-1),← ha 1,h,h]

private theorem endpoints (P : Process μ ℱ B) (hq : 0 < q) (hk : 0 < k)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hmX : Measurable[P.history q] X)
    (hmY : Measurable[P.history q] Y) (h : CylinderLaw μ B q X Y) (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ∈ Ioc 0 C) (h₀ : q ∈ s) (h₁ : C ∈ s) (v : ℝ → ℝ) :
    (∫ ω in cylinder B s v, (X * increment B k q C) ω ∂μ) =
      ∫ ω in cylinder B s v, (Y * increment B k q C) ω ∂μ := by
  induction s using Finset.induction_on_max generalizing C with
  | h0 => simp at h₀
  | step d t hd ih =>
    have eq : C = d := by
      rcases Finset.mem_insert.mp h₁ with h|h
      · exact h
      · exact False.elim ((hd C h).not_ge (hs d (Finset.mem_insert_self _ _)).2)
    subst C
    rcases Finset.mem_insert.mp h₀ with rfl|ht
    · simpa [increment] using h _ hs v
    have ht' : t.Nonempty := ⟨q,ht⟩
    let c := t.max' ht'
    have hc' : c ∈ t := t.max'_mem ht'
    have hqc : q ≤ c := t.le_max' q ht
    have htc : ∀ x ∈ t, x ∈ Ioc 0 c := fun x hx =>
      ⟨(hs x (Finset.mem_insert_of_mem hx)).1,t.le_max' x hx⟩
    have ha := ih htc ht hc'
    have he : cylinder B (insert d t) v =
        cylinder B t v ∩ {ω | orientation B d ω = v d} := by
      ext ω
      simp [cylinder,and_comm]
    rcases (cylinder B (insert d t) v).eq_empty_or_nonempty with hem|⟨w,hw⟩
    · simp [hem]
    have hy (x : ℝ) (hx : x ∈ insert d t) : v x = -1 ∨ v x = 1 := by
      rw [← hw x hx]
      exact sign_cases B x w
    have hm := P.sign_sub c _ (cylinder_seen B htc v)
    have hs' (ω : Ω) (hw' : ω ∈ cylinder B t v) := hw' c hc'
    have hh (T : Ω → ℝ) := P.weighted_increment (X := T) hqc (hq.trans_le hqc) (hd c hc') hk hm
      (hy c (Finset.mem_insert_of_mem hc')) (hy d (Finset.mem_insert_self _ _)) hs'
    rw [he,hh X hX hmX,hh Y hY hmY,ha]

theorem Process.increment_cylinders_later (P : Process μ ℱ B) (hq : 0 < q) (hqC : q ≤ C)
    (hk : 0 < k) (hX : Integrable X μ) (hY : Integrable Y μ) (hmX : Measurable[P.history q] X)
    (hmY : Measurable[P.history q] Y) (h : CylinderLaw μ B q X Y) :
    CylinderLaw μ B C (X * increment B k q C) (Y * increment B k q C) := by
  intro s hs
  have hx := P.increment_mul_int hqC k hX
  have hy := P.increment_mul_int hqC k hY
  apply forget hx hy P s q
  apply forget hx hy P (insert q s) C
  refine endpoints P hq hk hX hY hmX hmY h _ ?_
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)
  simp only [Finset.forall_mem_insert]
  exact ⟨⟨hq.trans_le hqC,le_rfl⟩,⟨hq,hqC⟩,hs⟩

assert_kernel_only Process.increment_mul_int
assert_kernel_only Process.increment_cylinders_later
assert_kernel_only Process.weighted_increment
end TetraStereo.Engine.RingSaddle.Wiener
end
