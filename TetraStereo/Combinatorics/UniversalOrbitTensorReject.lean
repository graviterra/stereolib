import TetraStereo.Combinatorics.UniversalOrbitTensorThreshold

/-!
# Both answers and arbitrary conventions at the boundary

On a short interval, pairs at the upper limit have opposite answers
at the two crossed corners. Each rectangle giving a single answer
can cover at most one of those pairs, whatever the convention used
on the boundary itself. Under strict tests the lower bound applies
to rejections alone. For closed tests rejections need only countably
many rectangles, including one to reject probes outside the branch.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
open Set Cardinal Filter
open scoped Topology

def Reject (S : Input → ℝ → Prop) (i : Input) (v : ℝ) := ¬ S i v

/-- All input pairs are covered and each rectangle gives a fixed answer.
Distinct rectangles may overlap. -/
def Decides {T : Type} (S : Input → ℝ → Prop)
    (A : T → Set Input) (B : T → Set ℝ) (out : T → Bool) :=
  ∀ i v, (∃ t, i ∈ A t ∧ v ∈ B t) ∧
    ∀ t, i ∈ A t → v ∈ B t → (out t = true ↔ S i v)

variable {lo hi : ℚ} (h : Window lo hi) (gap : lo < hi)
include h gap

theorem Window.crossed_corners :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (x : Ioo (0:ℝ) δ → Input) (y : Ioo (0:ℝ) δ → ℝ),
      (∀ j, sep (x j).val (y j) = hi) ∧
      ∀ i j, i < j → Strict lo hi (x i) (y j) ∧ (hi:ℝ) < sep (x j).val (y i) := by
  have hk : (hi:ℝ) < 2 := by exact_mod_cast h.below
  have lk : (lo:ℝ) < 2 := lt_trans (by exact_mod_cast gap : (lo:ℝ) < hi) hk
  let zero : Input := ⟨0,by norm_num⟩
  obtain ⟨v,p,_⟩ := h.dense_witness gap (strict_band lo hi) denseRange_id zero ∅
  have l : 0 < residual lo 0 v := lt_of_not_ge fun e => p.2.1.not_ge ((signs ..).1.mp e)
  have u : residual hi 0 v < 0 := lt_of_not_ge fun e => p.2.2.not_ge ((signs ..).2.mp e)
  have ct : Continuous (fun i => residual hi i v) := by unfold residual; fun_prop
  have near : ∀ᶠ i in 𝓝 (0:ℝ), residual hi i v < 0 :=
    ct.continuousAt.eventually (gt_mem_nhds u)
  obtain ⟨b,hb,inc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (near.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  let δ := min b (1/2)
  let J := ↥(Ioo (0:ℝ) δ)
  let x : J → Input := fun i => ⟨i.val,i.property.1.le,
    i.property.2.le.trans (min_le_right _ _)⟩
  choose y hy r using fun j : J => root (k := hi) (by exact_mod_cast h.above) hk (x j).property
  have above (j : J) : y j < v := by
    have hit : residual hi j.val v < 0 :=
      inc ⟨j.property.1,j.property.2.trans_le (min_le_left _ _)⟩
    have eq : residual hi j.val (y j) = 0 := r j
    rcases lt_trichotomy (y j) v with lt|e|gt
    · exact lt
    · rw [e] at eq
      exact (hit.ne eq).elim
    exact (hit.not_ge (eq.symm.le.trans (decreasing hk j.property.1.le gt (hy j).2).le)).elim
  refine ⟨δ,lt_min hb (by norm_num),x,y,fun j => (exact_sep ..).mp (r j),?_⟩
  intro i j lt
  have low : 0 < residual lo i.val (y j) :=
    (l.trans (increasing lk le_rfl i.property.1 p.1.2)).trans
      (decreasing lk i.property.1.le (above j) p.1.2)
  have rise (z : J) : residual hi (x i).val (y z) < residual hi (x j).val (y z) :=
    increasing hk i.property.1.le lt (hy z).2
  refine ⟨⟨hy j,lt_of_not_ge ?_,lt_of_not_ge ?_⟩,lt_of_not_ge ?_⟩
  · exact fun e => low.not_ge ((signs ..).1.mpr e)
  · exact fun e => ((rise j).trans_eq (r j)).not_ge ((signs ..).2.mpr e)
  exact fun e => ((r i).symm.trans_lt (rise i)).not_ge ((signs ..).1.mpr e)

theorem Window.transcript_bound {S : Input → ℝ → Prop} (band : Band lo hi S)
    {T : Type} {A : T → Set Input} {B : T → Set ℝ} {out : T → Bool}
    (ok : Decides S A B out) : 𝔠 ≤ #T := by
  obtain ⟨δ,hδ,x,y,_,cross⟩ := h.crossed_corners gap
  choose t ha hb using fun i => (ok (x i) (y i)).1
  have separate (i j : Ioo (0:ℝ) δ) (lt : i < j) (e : t i = t j) : False := by
    obtain ⟨yes,no⟩ := cross i j lt
    have bit := ((ok (x i) (y j)).2 (t i) (ha i) (e.symm ▸ hb j)).mpr (band.1 _ _ yes)
    exact no.not_ge (band.2 _ _ (((ok (x j) (y i)).2 (t i) (e.symm ▸ ha j) (hb i)).mp bit))
  have inj : Function.Injective t := by
    intro i j e
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (separate i j lt e).elim
    · exact eq
    exact (separate j i gt e.symm).elim
  rw [← mk_Ioo_real hδ]
  exact mk_le_of_injective inj

theorem Window.strict_reject : Minimum (Reject (Strict lo hi)) 𝔠 := by
  constructor
  · refine ⟨Input,fun i => {i},fun i => {v | Reject (Strict lo hi) i v},interval_card,?_⟩
    intro i v
    simp
  intro T A B valid
  obtain ⟨δ,hδ,x,y,diag,cross⟩ := h.crossed_corners gap
  have no (i) : Reject (Strict lo hi) (x i) (y i) := fun yes => yes.2.2.ne (diag i)
  choose t ha hb using fun i => (valid _ _).mpr (no i)
  have separate (i j : Ioo (0:ℝ) δ) (lt : i < j) (e : t i = t j) : False :=
    ((valid (x i) (y j)).mp ⟨t i,ha i,e.symm ▸ hb j⟩) (cross i j lt).1
  have inj : Function.Injective t := by
    intro i j e
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (separate i j lt e).elim
    · exact eq
    exact (separate j i gt e.symm).elim
  rw [← mk_Ioo_real hδ]
  exact mk_le_of_injective inj

theorem Window.closed_reject : Minimum (Reject (ClosedTest lo hi)) ℵ₀ := by
  classical
  have lower {T : Type} (A : T → Set Input) (B : T → Set ℝ)
      (ok : Exact (Reject (ClosedTest lo hi)) A B) : ℵ₀ ≤ #T := by
    by_contra! small
    haveI : Finite T := lt_aleph0_iff_finite.mp small
    let code : Input → Set T := fun i => {t | i ∈ A t}
    have inj : Function.Injective code := by
      intro i j e
      apply h.dense_separates gap (weak_band lo hi true) denseRange_id
      ext y
      change ClosedTest lo hi i y ↔ ClosedTest lo hi j y
      apply not_iff_not.mp
      change Reject _ i y ↔ Reject _ j y
      rw [← ok i,← ok j]
      exact exists_congr fun t => and_congr_left' (Set.ext_iff.mp e t)
    have bound : #Input ≤ ℵ₀ := (mk_le_of_injective inj).trans mk_le_aleph0
    exact aleph0_lt_continuum.not_ge (interval_card.symm.le.trans bound)
  let outside : Input → ℝ → Prop := fun i v => sep i.val v ∉ Icc (lo:ℝ) hi
  have opened (i : Input) : IsOpen {v | outside i v} :=
    isClosed_Icc.isOpen_compl.preimage (sep_cont i.val)
  obtain ⟨T,c,A,B,ok⟩ := open_cover outside opened
  let A' : Option T → Set Input := fun t => t.elim univ A
  let B' : Option T → Set ℝ := fun t => t.elim (Ioo (-1:ℝ) 0)ᶜ B
  have good : Exact (Reject (ClosedTest lo hi)) A' B' := by
    intro i v
    have test : ClosedTest lo hi i v ↔ v ∈ Ioo (-1:ℝ) 0 ∧ sep i.val v ∈ Icc (lo:ℝ) hi := by
      simp only [ClosedTest,relation,future_iff,atValue,true_implies]
    rw [Reject,test]
    constructor
    · rintro ⟨_|t,a,b⟩ ⟨u,w⟩
      · exact b u
      exact ((ok i v).mp ⟨t,a,b⟩) w
    intro reject
    by_cases gate : v ∈ Ioo (-1:ℝ) 0
    · have miss : outside i v := fun e => reject ⟨gate,e⟩
      obtain ⟨t,a,b⟩ := (ok i v).mpr miss
      exact ⟨some t,a,b⟩
    exact ⟨none,mem_univ i,gate⟩
  exact ⟨⟨Option T,A',B',le_antisymm mk_le_aleph0 (lower _ _ good),good⟩,fun A B => lower A B⟩

theorem Window.both_answers :
    (Minimum (Strict lo hi) ℵ₀ ∧ Minimum (Reject (Strict lo hi)) 𝔠) ∧
    (Minimum (ClosedTest lo hi) 𝔠 ∧ Minimum (Reject (ClosedTest lo hi)) ℵ₀) :=
  ⟨⟨h.strict_minimum gap,h.strict_reject gap⟩,h.closed_minimum,h.closed_reject gap⟩

assert_kernel_only Window.closed_reject
assert_kernel_only Window.both_answers
assert_kernel_only Window.crossed_corners
assert_kernel_only Window.transcript_bound
assert_kernel_only Window.strict_reject
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
