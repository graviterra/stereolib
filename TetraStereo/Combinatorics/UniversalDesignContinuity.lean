import TetraStereo.Combinatorics.UniversalNoiseReadings
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic

/-!
# When a whole language has a uniform positive decoding radius

L may be any statistic, including a predicate on all words. Only the
sensors h must be continuous. There are finitely many real readings, with
strictly positive width multipliers in the equivalence. A report can have
up to t arbitrary failures. Two explanations need not fail on the same indices.
-/

namespace TetraStereo.Combinatorics.Universal.Design.Stability

open Noise Set Filter
open scoped Topology

variable {X Y ι : Type} [Fintype ι]

def Separate (D : Set X) (L : X → Y) (h : X → ι → ℝ) (t : ℕ) (w : ι → ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, L x ≠ L y → Far t w (h x) (h y)

def Positive (D : Set X) (L : X → Y) (h : X → ι → ℝ) (t : ℕ) (w : ι → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Separate D L h t (fun i => r * w i)

variable {D : Set X} {L : X → Y} {h : X → ι → ℝ} {t : ℕ} {w : ι → ℝ}

/-- No default answer in Y is required, even when the domain is empty. -/
def Recovers (D : Set X) (L : X → Y) (h : X → ι → ℝ) (t : ℕ) (w : ι → ℝ) : Prop :=
  ∃ d : (ι → ℝ) → Option Y, ∀ x ∈ D, ∀ z, Fits t w (h x) z → d z = some (L x)

theorem recovers_iff (hw : ∀ i, 0 ≤ w i) :
    Recovers D L h t w ↔ Separate D L h t w := by
  classical
  constructor
  · rintro ⟨d,hd⟩ x hx y hy ne
    by_contra near
    obtain ⟨z,a,b⟩ := (overlap_iff t w _ _ hw).mpr near
    exact ne (Option.some.inj ((hd x hx z a).symm.trans (hd y hy z b)))
  intro sep
  let compatible (z : ι → ℝ) := ∃ x ∈ D, Fits t w (h x) z
  refine ⟨fun z => if e : compatible z then some (L e.choose) else none,?_⟩
  intro x hx z hfit
  have e : compatible z := ⟨x,hx,hfit⟩
  simp only [dif_pos e]
  apply congrArg some
  by_contra ne
  exact ((overlap_iff t w _ _ hw).mp ⟨z,e.choose_spec.2,hfit⟩)
    (sep _ e.choose_spec.1 x hx ne)

/-- One decoder works simultaneously for every smaller closed tolerance. -/
theorem positive_iff_decoder (hw : ∀ i, 0 ≤ w i) :
    Positive D L h t w ↔
    ∃ r : ℝ, 0 < r ∧ ∃ d : (ι → ℝ) → Option Y, ∀ s ∈ Icc 0 r,
      ∀ x ∈ D, ∀ z, Fits t (fun i => s*w i) (h x) z → d z = some (L x) := by
  constructor
  · rintro ⟨r,hr,sep⟩
    obtain ⟨d,hd⟩ := (recovers_iff (fun i => mul_nonneg hr.le (hw i))).mpr sep
    refine ⟨r,hr,d,?_⟩
    intro s hs x hx z fit
    apply hd x hx
    apply le_trans (Finset.card_le_card _) fit
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hs.2 (hw i)) (Finset.mem_filter.mp hi).2⟩
  rintro ⟨r,hr,d,hd⟩
  exact ⟨r,hr,(recovers_iff (fun i => mul_nonneg hr.le (hw i))).mp
    ⟨d,hd r ⟨hr.le,le_rfl⟩⟩⟩

theorem Positive.exact (p : Positive D L h t w) (hw : ∀ i, 0 ≤ w i) :
    Separate D L h t 0 := by
  obtain ⟨r,hr,s⟩ := p
  intro x hx y hy ne
  apply lt_of_lt_of_le (s x hx y hy ne)
  apply Finset.card_le_card
  intro i hi
  have gap := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_nonneg hr.le (hw i)) (by norm_num)) gap⟩

variable [TopologicalSpace X]

/-- A fixed positive radius enforces local constancy without compactness. -/
theorem Positive.locally_constant (p : Positive D L h t w)
    (hc : ContinuousOn h D) (hw : ∀ i, 0 < w i) : IsLocallyConstant (D.restrict L) := by
  obtain ⟨r,hr,s⟩ := p
  have cont := continuousOn_iff_continuous_restrict.mp hc
  refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
  intro x
  have close : ∀ᶠ y : D in 𝓝 x, ∀ i, |h x i - h y i| < 2 * (r*w i) := by
    rw [eventually_all]
    intro i
    have c : Continuous (fun y : D => |h x i - h y i|) :=
      (continuous_const.sub ((continuous_apply i).comp cont)).abs
    apply c.continuousAt.eventually_lt continuousAt_const
    simp only [sub_self,abs_zero]
    exact mul_pos (by norm_num) (mul_pos hr (hw i))
  filter_upwards [close] with y hy
  by_contra ne
  have gap := s x x.property y y.property (Ne.symm ne)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) gap)
  exact (hy i).not_gt (Finset.mem_filter.mp hi).2

/-- All channels witnessing strict separation continue to witness it
when both sensor inputs and the radius move sufficiently little. -/
private theorem near_far {U : Type} [TopologicalSpace U] {f : U → ι → ℝ}
    (hc : Continuous f) (w : ι → ℝ) (x y : U) (far : Far t 0 (f x) (f y)) :
    ∀ᶠ z : ℝ × U × U in 𝓝 (0,x,y),
      Far t (fun i => z.1*w i) (f z.2.1) (f z.2.2) := by
  let A := Finset.univ.filter fun i => 2 * (0 : ℝ) < |f x i - f y i|
  have stay : ∀ᶠ z : ℝ × U × U in 𝓝 (0,x,y),
      ∀ i ∈ A, 2*(z.1*w i) < |f z.2.1 i - f z.2.2 i| := by
    rw [eventually_all_finset]
    intro i hi
    have a : Continuous (fun z : ℝ × U × U => 2*(z.1*w i)) :=
      continuous_const.mul (continuous_fst.mul continuous_const)
    have b : Continuous (fun z : ℝ × U × U => |f z.2.1 i - f z.2.2 i|) := by
      have ci := (continuous_apply i).comp hc
      exact ((ci.comp continuous_snd.fst).sub (ci.comp continuous_snd.snd)).abs
    apply a.continuousAt.eventually_lt b.continuousAt
    simpa only [zero_mul] using (Finset.mem_filter.mp hi).2
  filter_upwards [stay] with z hz
  have card : 2*t < A.card := far
  apply lt_of_lt_of_le card
  exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,hz i hi⟩

/-- On a compact domain, exact separation between locally constant answers
extends to a common positive tolerance. All distinct answer pairs share r. -/
theorem uniform (hd : IsCompact D) (hc : ContinuousOn h D)
    (hl : IsLocallyConstant (D.restrict L)) (sep : Separate D L h t 0) :
    Positive D L h t w := by
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp hd
  have ck : IsCompact (univ : Set (D × D)) := isCompact_univ
  let P (r : ℝ) (z : D × D) :=
    L z.1 = L z.2 ∨ Far t (fun i => r*w i) (h z.1) (h z.2)
  have all : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z ∈ (univ : Set (D × D)), P r z := by
    apply ck.eventually_forall_of_forall_eventually
    rintro ⟨x,y⟩ _
    by_cases eq : L x = L y
    · have cx : Continuous (fun z : ℝ × D × D => z.2.1) := continuous_snd.fst
      have cy : Continuous (fun z : ℝ × D × D => z.2.2) := continuous_snd.snd
      have a := cx.continuousAt (x := ((0 : ℝ),x,y)) |>.eventually (hl.eventually_eq x)
      have b := cy.continuousAt (x := ((0 : ℝ),x,y)) |>.eventually (hl.eventually_eq y)
      filter_upwards [a,b] with z hx hy
      exact Or.inl (hx.trans (eq.trans hy.symm))
    have far := near_far (continuousOn_iff_continuous_restrict.mp hc) w x y
      (sep x x.property y y.property eq)
    exact far.mono fun _ hz => Or.inr hz
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,ok⟩ := (pos.and (all.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r,hr,?_⟩
  intro x hx y hy ne
  exact (ok (⟨x,hx⟩,⟨y,hy⟩) (mem_univ _)).resolve_left ne

theorem positive_iff (hd : IsCompact D) (hc : ContinuousOn h D) (hw : ∀ i, 0 < w i) :
    Positive D L h t w ↔ IsLocallyConstant (D.restrict L) ∧ Separate D L h t 0 :=
  ⟨fun p => ⟨p.locally_constant hc hw,p.exact (fun i => (hw i).le)⟩,
    fun g => uniform hd hc g.1 g.2⟩

theorem connected_iff (hd : IsPreconnected D) (hc : ContinuousOn h D) (hw : ∀ i, 0 < w i) :
    Positive D L h t w ↔ ∀ x ∈ D, ∀ y ∈ D, L x = L y := by
  constructor
  · intro p x hx y hy
    haveI : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hd
    exact (p.locally_constant hc hw).apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩
  intro eq
  exact ⟨1,zero_lt_one,fun x hx y hy ne => (ne (eq x hx y hy)).elim⟩

theorem Positive.finite_answers (p : Positive D L h t w) (hd : IsCompact D)
    (hc : ContinuousOn h D) (hw : ∀ i, 0 < w i) : (L '' D).Finite := by
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp hd
  rw [← Set.range_restrict]
  exact (p.locally_constant hc hw).range_finite

assert_kernel_only recovers_iff
assert_kernel_only positive_iff_decoder
assert_kernel_only Positive.exact
assert_kernel_only Positive.locally_constant
assert_kernel_only uniform
assert_kernel_only positive_iff
assert_kernel_only connected_iff
assert_kernel_only Positive.finite_answers

end TetraStereo.Combinatorics.Universal.Design.Stability
