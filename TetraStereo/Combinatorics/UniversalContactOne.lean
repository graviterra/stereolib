import TetraStereo.Combinatorics.UniversalContactPairTest
import TetraStereo.Combinatorics.UniversalContactSimplePose
import TetraStereo.Combinatorics.UniversalContactSimpleList
import TetraStereo.Combinatorics.UniversalContactCompiler

/-!
# One parity test suffices even for injective poses

When a tied pair would flatten at S, the strict ceiling must apply.
Any marked cell containing an injective pose then starts strictly
below S. Move its left endpoint forward to a single common
predecessor of S. The predecessor may include extra spurious events,
provided it dominates all earlier cell starts and stays below S.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data
open Set

variable {J E : Type} [DecidableEq J] {D : Data J E}

def Clear (D : Data J E) (s : ℝ) :=
  ∀ x y, x ≠ y → D.K x = D.K y → s < 4-D.K x

def Earlier (D : Data J E) (r : ℝ) :=
  ((D.l:ℝ) < D.S → r < D.S) ∧
    ∀ s : ℝ, s < D.S →
      Candidate D.l (min (D.L:ℝ) D.top) (fun e : {e // e ∈ D.es} => D.K (D.i e.val))
        (fun e => D.K (D.j e.val)) (fun e => D.lo e.val) (fun e => D.hi e.val) s → s ≤ r

theorem one_iff (h : D.Listed) (v : D.Valid) {r : ℚ} (prev : D.Earlier r)
    {t : ℚ} (pick : (D.Clear D.S → t = D.S) ∧ (¬ D.Clear D.S → t = r)) :
    (D.trialM D.pairsM.out D.S t).out = true ↔
      ∃ p ∈ D.region, Function.Injective p := by
  letI := h.inhabited
  rw [trialM_iff h v D.S_top]
  constructor
  · rintro ⟨⟨l,u⟩,b,f,d⟩
    have pos := v.pos.trans_le l
    have cap := u.trans D.S_top
    obtain ⟨p,fit,marks⟩ := (v.peak h).marked v.hK pos cap b
    exact ⟨p,⟨⟨_,⟨l,u.trans (D.S_cap.trans (min_le_left _ _))⟩,fit⟩,
      (marks.bands fit pos cap (v.top_lt h)).mp f⟩,(marks.injective_iff fit pos v.hK).mpr d⟩
  intro yes
  obtain ⟨s,cand,band,b,f,d⟩ := (simple_events_list (L := (D.L:ℝ))
    (i := D.i) (j := D.j) (lo := fun e => (D.lo e:ℝ)) (hi := fun e => (D.hi e:ℝ))
    D.es (v.peak h) v.pos v.hK).mp yes
  have reach : s ≤ (D.S:ℝ) ∧ ∀ u ∈ Icc s (D.S:ℝ), D.accepts b u := by
    rw [D.common_real]
    exact common_transfer (v.peak h) v.hK band.2 f
  suffices hits : (t:ℝ) ∈ Icc s (D.S:ℝ) ∧ D.Clear t from
    ⟨⟨band.1.trans hits.1.1,hits.1.2⟩,b,reach.2 _ hits.1,
      fun x y ne eq => ⟨hits.2 x y ne eq,(d x y ne eq).2⟩⟩
  by_cases clear : D.Clear D.S
  · rw [pick.1 clear]
    exact ⟨⟨reach.1,le_rfl⟩,clear⟩
  rw [pick.2 clear]
  have lt := reach.1.lt_of_ne fun eq => clear (eq ▸ (show D.Clear s from
    fun x y ne e => (d x y ne e).1))
  have below := prev.1 (band.1.trans_lt lt)
  exact ⟨⟨prev.2 s lt cand,below.le⟩,fun x _ _ _ =>
    below.trans_le (D.S_top.trans (v.top_le h x))⟩

assert_kernel_only one_iff

end TetraStereo.Combinatorics.Universal.Flip.Fan.Data
