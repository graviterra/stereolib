import TetraStereo.Combinatorics.UniversalContactIdentity
import Mathlib.Topology.Order.Compact

/-!
# Finite endpoint tests for contact bands on a fan

At a positive contact bound the circle equation determines the shared
parameter by rational operations. At zero the equation instead forces
equal tip parameters. The zero branch is locally constant before the
upper limit. Thus either endpoint of a nonempty feasible set is a
boundary of the parameter interval or a positive contact event.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open Set Filter Topology

noncomputable def event (a b D : ℝ) : ℝ := 4 - 4*a*b*D/(4*a*b-(a+b-D)^2)

def Candidate {E : Type} (l H : ℝ) (a b lo hi : E → ℝ) (s : ℝ) : Prop :=
  s = l ∨ s = H ∨ ∃ e D, (D = lo e ∨ D = hi e) ∧ 0 < D ∧ s = event (a e) (b e) D

theorem event_forced {a b D s : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < D)
    (eq : (4-s)*(4*a*b-(a+b-D)^2) = 4*a*b*D) : s = event a b D := by
  have nz : 4*a*b-(a+b-D)^2 ≠ 0 := by
    intro h
    rw [h,mul_zero] at eq
    exact (show 0 < 4*a*b*D by positivity).ne eq
  rw [event,← (eq_div_iff nz).mpr eq]
  ring

/-- A zero contact strictly inside the parameter band cannot be an
isolated contact. The nonzero branch stays a positive distance away. -/
theorem contact_zero_near {l H a b s : ℝ} {d : ℝ → ℝ} (ht : H < 4) (ha : 0 < a)
    (cap : H ≤ 4-a) (cont : Continuous d)
    (circle : ∀ t ∈ Icc l H, (4-t)*(4*a*b-(a+b-d t)^2) = 4*a*b*d t)
    (left : l < s) (right : s < H) (zero : d s = 0) : ∀ᶠ t in 𝓝 s, d t = 0 := by
  have eq := circle s ⟨left.le,right.le⟩
  rw [zero,mul_zero,sub_zero] at eq
  have zeroQ := (mul_eq_zero.mp eq).resolve_left (sub_pos.mpr (right.trans ht)).ne'
  have same : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [zeroQ]))
  subst b
  have sep : 4*a^2 < (4-s)*(4*a-d s) := by
    rw [zero,sub_zero]
    have lt : a < 4-s := by linarith only [right,cap]
    linarith only [mul_lt_mul_of_pos_right lt ha]
  have c : Continuous (fun t => (4-t)*(4*a-d t)) := by fun_prop
  have near : ∀ᶠ t in 𝓝 s, 4*a^2 < (4-t)*(4*a-d t) :=
    c.continuousAt.eventually (lt_mem_nhds sep)
  filter_upwards [Icc_mem_nhds left right,near] with t ht' gt
  by_contra ne
  apply gt.ne'
  apply mul_left_cancel₀ ne
  linarith only [circle t ht']

variable {E : Type} [Finite E] {l H : ℝ} {a b lo hi : E → ℝ} {d : E → ℝ → ℝ}

private def allowed (l H : ℝ) (lo hi : E → ℝ) (d : E → ℝ → ℝ) : Set ℝ :=
  Icc l H ∩ {s | ∀ e, d e s ∈ Icc (lo e) (hi e)}

omit [Finite E] in
private theorem allowed_compact (l H : ℝ) (lo hi : E → ℝ) (cont : ∀ e, Continuous (d e)) :
    IsCompact (allowed l H lo hi d) := by
  apply isCompact_Icc.inter_right
  rw [setOf_forall]
  exact isClosed_iInter fun e => isClosed_Icc.preimage (cont e)

variable (ht : H < 4) (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e) (cap : ∀ e, H ≤ 4-a e)
    (cont : ∀ e, Continuous (d e)) (nn : ∀ e, ∀ s ∈ Icc l H, 0 ≤ d e s)
    (circle : ∀ e, ∀ s ∈ Icc l H, (4-s)*(4*a e*b e-(a e+b e-d e s)^2) = 4*a e*b e*d e s)

include ht ha hb cap cont nn circle

private theorem allowed_near {s : ℝ} (hs : s ∈ allowed l H lo hi d)
    (miss : ¬ Candidate l H a b lo hi s) : allowed l H lo hi d ∈ 𝓝 s := by
  have left := lt_of_le_of_ne hs.1.1 (fun h => miss (Or.inl h.symm))
  have right := lt_of_le_of_ne hs.1.2 (fun h => miss (Or.inr (Or.inl h)))
  apply Filter.inter_mem (Icc_mem_nhds left right)
  change ∀ᶠ t in 𝓝 s, ∀ e, d e t ∈ Icc (lo e) (hi e)
  apply Filter.eventually_all.mpr
  intro e
  rcases (nn e s hs.1).eq_or_lt with zero|pos
  · filter_upwards [contact_zero_near ht (ha e) (cap e) (cont e) (circle e)
      left right zero.symm] with t eq
    rw [eq,zero]
    exact hs.2 e
  have no (atBound : d e s = lo e ∨ d e s = hi e) : False :=
    miss (Or.inr (Or.inr ⟨e,d e s,atBound,pos,event_forced (ha e) (hb e) pos (circle e s hs.1)⟩))
  have lower := lt_of_le_of_ne (hs.2 e).1 (fun h => no (Or.inl h.symm))
  have upper := lt_of_le_of_ne (hs.2 e).2 (fun h => no (Or.inr h))
  exact (cont e).continuousAt.eventually (Icc_mem_nhds lower upper)

variable (sol : ∃ s ∈ Icc l H, ∀ e, d e s ∈ Icc (lo e) (hi e))
include sol

theorem event_least :
    ∃ s ∈ Icc l H, Candidate l H a b lo hi s ∧ (∀ e, d e s ∈ Icc (lo e) (hi e)) ∧
      ∀ t ∈ Icc l H, (∀ e, d e t ∈ Icc (lo e) (hi e)) → s ≤ t := by
  obtain ⟨s,mem,best⟩ := (allowed_compact l H lo hi cont).exists_isLeast sol
  refine ⟨s,mem.1,?_,mem.2,fun t h h' => best ⟨h,h'⟩⟩
  by_contra miss
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp
    (allowed_near ht ha hb cap cont nn circle mem miss)
  have small : s - ε/2 ∈ Metric.ball s ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [pos]
  exact (sub_lt_self s (half_pos pos)).not_ge (best (sub small))

theorem event_greatest :
    ∃ s ∈ Icc l H, Candidate l H a b lo hi s ∧ (∀ e, d e s ∈ Icc (lo e) (hi e)) ∧
      ∀ t ∈ Icc l H, (∀ e, d e t ∈ Icc (lo e) (hi e)) → t ≤ s := by
  obtain ⟨s,mem,best⟩ := (allowed_compact l H lo hi cont).exists_isGreatest sol
  refine ⟨s,mem.1,?_,mem.2,fun t h h' => best ⟨h,h'⟩⟩
  by_contra miss
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp
    (allowed_near ht ha hb cap cont nn circle mem miss)
  have small : s + ε/2 ∈ Metric.ball s ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [pos]
  exact (lt_add_of_pos_right s (half_pos pos)).not_ge (best (sub small))

theorem event_witness :
    ∃ s ∈ Icc l H, Candidate l H a b lo hi s ∧ ∀ e, d e s ∈ Icc (lo e) (hi e) := by
  obtain ⟨s,mem,cand,ok,_⟩ := event_least ht ha hb cap cont nn circle sol
  exact ⟨s,mem,cand,ok⟩

assert_kernel_only event_forced
assert_kernel_only contact_zero_near
assert_kernel_only event_least
assert_kernel_only event_greatest
assert_kernel_only event_witness

end TetraStereo.Combinatorics.Universal.Flip.Fan
