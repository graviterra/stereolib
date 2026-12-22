import TetraStereo.Engine.RingRotorSplitAnalyticBinary
import Mathlib.Data.Set.Countable

/-!
# Identification near the exceptional variance and countable gains
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse
open Bridge Set Filter
open scoped Topology

structure Separated (p q : Pair) (x : ℝ) : Prop where
  pos : 0 < x
  low : x ≠ critical p
  high : x ≠ critical q
  gap : p.v^2 + p.u^2/x < (q.u+q.v)^2/(1+x)

variable {p q : Pair} {x : ℝ}

/-- A punctured neighborhood works on both sides of the critical point. -/
theorem near_low (hu : p.u < q.u) (hv : p.v = q.v) :
    ∀ᶠ x in 𝓝[≠] (critical p), Separated p q x := by
  have hc := critical_pos p
  have hl : critical p < critical q := by
    rw [critical,critical,hv]
    exact div_lt_div_of_pos_right hu q.hv
  have he : p.v^2 + p.u^2/(critical p) < (q.u+q.v)^2/(1+critical p) := by
    have hp := p.hu
    have hq := q.hu
    have h₁ := p.hv
    rw [lt_div_iff₀ (by positivity),←hv]
    calc
      _ = (p.u+p.v)^2 := by unfold critical; field_simp; ring
      _ < _ := by nlinarith [mul_pos h₁ (sub_pos.mpr hu)]
  have ha : ContinuousAt (fun x : ℝ => p.v^2 + p.u^2/x) (critical p) :=
    continuousAt_const.add (continuousAt_const.div continuousAt_id hc.ne')
  have hb : ContinuousAt (fun x : ℝ => (q.u+q.v)^2/(1+x)) (critical p) :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by positivity)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hc),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hl),
    (ha.eventually_lt hb he).filter_mono nhdsWithin_le_nhds] with x hx h₁ h₂ h₃
  exact ⟨h₁,hx,ne_of_lt h₂,h₃⟩

namespace Separated
variable (I : Separated p q x)
include I

theorem ordered {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    step p.v x p.u a < step q.v x q.u b := by
  have hu := (step_minimum p.v p.u 1 I.pos ha).2 (Set.mem_range_self 0)
  simp [cost] at hu
  apply (hu.trans_lt I.gap).trans_le
  have hl := tail_mono q I.pos (le_refl 0) hb
  simpa [response,step] using hl

theorem decode {r s : Pair} {a b : ℝ} (hr : symbol p q r) (hs : symbol p q s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : step r.v x r.u a = step s.v x s.u b) :
    r = s ∧ a = b := by
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl
  · exact ⟨rfl,tail_inj _ I.pos I.low ha hb h⟩
  · exact ((I.ordered ha hb).ne h).elim
  · exact ((I.ordered hb ha).ne h.symm).elim
  · exact ⟨rfl,tail_inj _ I.pos I.high ha hb h⟩

theorem single_finite {l m : List Pair} (hl : ∀ r ∈ l, symbol p q r)
    (hm : ∀ r ∈ m, symbol p q r) (h : record l x = record m x) : l = m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons r m => exact ((record_pos r m x I.pos).ne h).elim
  | cons r l ih =>
    cases m with
    | nil => exact ((record_pos r l x I.pos).ne' h).elim
    | cons s m =>
      obtain ⟨e,d⟩ := I.decode (hl r (by simp)) (hm s (by simp))
        ((record_regular l).1 x I.pos) ((record_regular m).1 x I.pos) h
      rw [e,ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        (fun t ht => hm t (List.mem_cons_of_mem _ ht)) d]

theorem single_infinite {S T : ℕ → Pair} (hS : ∀ i, symbol p q (S i))
    (hT : ∀ i, symbol p q (T i)) (h : infoAt S 0 x = infoAt T 0 x) : S = T := by
  have hp (i : ℕ) (hi : infoAt S i x = infoAt T i x) :
      S i = T i ∧ infoAt S (i+1) x = infoAt T (i+1) x := by
    rw [unfold_infoAt S i x I.pos,unfold_infoAt T i x I.pos] at hi
    exact I.decode (hS i) (hT i) (info_pos S _ x I.pos).le (info_pos T _ x I.pos).le hi
  have he (i : ℕ) : infoAt S i x = infoAt T i x := by
    induction i with
    | zero => exact h
    | succ i ih => exact (hp i ih).2
  exact funext (fun i => (hp i (he i)).1)

theorem single_distinct {l : List Pair} {S : ℕ → Pair} (hl : ∀ r ∈ l, symbol p q r)
    (hS : ∀ i, symbol p q (S i)) (i : ℕ) : record l x ≠ infoAt S i x := by
  induction l generalizing i with
  | nil => exact (info_pos S i x I.pos).ne
  | cons r l ih =>
    intro h
    rw [unfold_infoAt S i x I.pos] at h
    have d := I.decode (hl r (by simp)) (hS i)
      ((record_regular l).1 x I.pos) (info_pos S _ x I.pos).le h
    exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) (i+1) d.2

end Separated

def runClock (p q : Pair) (n i : ℕ) : Pair := if i < n then p else q

theorem first_change {S : ℕ → Pair} (hs : Binary p q S) (h₀ : S 0 = p) :
    S = (fun _ => p) ∨
    ∃ n : ℕ, 0 < n ∧ S n = q ∧ ∀ i ≤ n, S i = runClock p q n i := by
  classical
  by_cases ht : ∀ i, S i = p
  · exact Or.inl (funext ht)
  rw [not_forall] at ht
  let n := Nat.find ht
  have hn : S n = q := (hs n).resolve_left (Nat.find_spec ht)
  have hpos : n ≠ 0 := fun h => Nat.find_spec ht (by change S n = p; rw [h,h₀])
  right
  refine ⟨n,Nat.pos_of_ne_zero hpos,hn,?_⟩
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · simp [runClock,hn]
  · simp [runClock,hi,not_not.mp (Nat.find_min ht hi)]

def halved (x : ℝ) (S : ℕ → Pair) := infoAt S 0 (x/4) / infoAt S 0 x

theorem countable_halving (hl : critical p = x/4) (hh : critical q = x) :
    Countable (halved x '' {S | Binary p q S}) := by
  have hc : Set.Countable (insert (halved x (fun _ => p))
      (insert (halved x (fun _ => q))
        (range (fun n => halved x (runClock p q n)) ∪
         range (fun n => halved x (runClock q p n))))) :=
    ((countable_range _).union (countable_range _)).insert _ |>.insert _
  apply hc.mono
  rintro _ ⟨S,hS,rfl⟩
  change Binary p q S at hS
  rcases hS 0 with hp|hq
  · rcases first_change hS hp with rfl|⟨n,_,hn,he⟩
    · exact mem_insert _ _
    · have h := halving_loss (S := S) (T := runClock p q n) 0 n
        (by rw [hp,hl]) (by rw [hn,hh]) (by simpa using he)
      exact Or.inr (Or.inr (Or.inl ⟨n,h.symm⟩))
  · have hs' : Binary q p S := fun i => (hS i).symm
    rcases first_change hs' hq with rfl|⟨n,_,hn,he⟩
    · exact Or.inr (mem_insert _ _)
    · have h := halving_loss (S := S) (T := runClock q p n) n 0
        (by rw [hn,hl]) (by rw [hq,hh]) (by simpa using he)
      exact Or.inr (Or.inr (Or.inr ⟨n,h.symm⟩))

assert_kernel_only near_low
assert_kernel_only Separated.ordered
assert_kernel_only Separated.decode
assert_kernel_only Separated.single_finite
assert_kernel_only Separated.single_infinite
assert_kernel_only Separated.single_distinct
assert_kernel_only first_change
assert_kernel_only countable_halving
end TetraStereo.Engine.RingSaddle.Inverse
end
