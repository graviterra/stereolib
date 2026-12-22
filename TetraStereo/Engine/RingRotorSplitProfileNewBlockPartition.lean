import TetraStereo.Engine.RingRotorSplitProfileNewBlockCount

/-!
# Accumulated errors for both integrated counts, from the clock alone

A partition is certified by quiet cells (zero roots) and transition
cells (one simple root apiece). The error budget of a transition
cell comprises the logistic tails outside it and its comparison error.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse
namespace Block
open MeasureTheory

variable {a l h δ : ℝ} {S : ℕ → ℝ} {N : Option ℕ} {k : ℕ}

def Cell (a : ℝ) (S : ℕ → ℝ) (N : Option ℕ) (l h : ℝ) (k : ℕ) (δ : ℝ) :=
  (k = 0 ∧ ∃ high u n, 0 < u ∧ u < n ∧ covers n N ∧
    quiet high a S u n l (h+1/2) < 1/8 ∧ 2*quiet high a S u n l h ≤ δ) ∨
  (k = 1 ∧ ∃ (p : Patch) (ε : ℝ), p.left = l ∧ p.right = h ∧
    0 < ε ∧ ε ≤ 1 ∧ ε^4 ≤ 1/2 ∧ tolerance ε ≤ 1/16 ∧ p.Valid a S N (ε^4) ∧
    2*tolerance ε*(h-l) + |logistic (p.center a S) h - logistic (p.center a S) l - 1| ≤ δ)

def roots (K : Curve) (l h : ℝ) := {x ∈ Icc l h | slope K x = 1/2}

theorem Cell.correct (hd : Cell a S N l h k δ) (ha : 0 < a) (hS : S 0 = 0)
    (hn : covers 1 N) (hlh : l ≤ h) :
    let K := tail ha S 0 N
    (roots K l h).Finite ∧ (roots K l h).ncard = k ∧ roots K l h ⊆ Ioo l h ∧
      ∀ v, |(∫ x in l..h, signal v K x) - k| ≤ δ := by
  dsimp only
  obtain ⟨hs,hk⟩ := regular ha S hn
  rcases hd with ⟨rfl,high,u,n,hu,hu',hn',hq,hδ⟩|⟨rfl,p,ε,rfl,rfl,he,he',he'',ht,hp,hδ⟩
  · have empty : roots (tail ha S 0 N) l h = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro x ⟨hx,hx'⟩
      have hh := (plateau high ha hS hu hu' hn' (by norm_num : (0:ℝ)<1/2)
        hx.1 (add_le_add hx.2 le_rfl) (by norm_num;exact hq)).excludes hk
      rcases hh with h|h <;> linarith
    rw [empty]
    refine ⟨finite_empty,by simp,empty_subset _,?_⟩
    intro v
    simpa using (quiet_counts high v ha hS hu hu' hn' hlh).trans hδ
  · have hm := hp.matching ha hS he''
    obtain ⟨r,hr,hx,_,hr',hu⟩ := hm.half hs he he' ht hp.lo hp.hi
    have hs' : roots (tail ha S 0 N) p.left p.right = {r} := by
      ext y
      exact ⟨fun hy => hu y hy.1 hy.2,fun hy => by
        rw [Set.mem_singleton_iff] at hy
        exact hy.symm ▸ (show r ∈ roots (tail ha S 0 N) p.left p.right from ⟨hr,hx⟩)⟩
    rw [hs']
    refine ⟨finite_singleton _,by simp,singleton_subset_iff.mpr ⟨?_,?_⟩,?_⟩
    · linarith [hp.lo,abs_le.mp hr']
    · linarith [hp.hi,abs_le.mp hr']
    intro v
    rw [Nat.cast_one]
    exact (abs_sub_le _ _ _).trans ((add_le_add (counts hm hk hs he he' v hlh) le_rfl).trans hδ)

theorem partition (ha : 0 < a) (hS : S 0 = 0) (hn : covers 1 N) (m : ℕ)
    (x δ : ℕ → ℝ) (k : ℕ → ℕ) (hx : Monotone x)
    (hd : ∀ i < m, Cell a S N (x i) (x (i+1)) (k i) (δ i)) (v : Bool) :
    |(∫ t in x 0..x m, signal v (tail ha S 0 N) t) - (∑ i ∈ Finset.range m, k i : ℕ)| ≤
      ∑ i ∈ Finset.range m, δ i := by
  have hi := continuous_signal (regular ha S hn).2 v
  rw [← intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := m)
    (fun _ _ => hi.intervalIntegrable _ _),Nat.cast_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi'
  exact ((hd i (Finset.mem_range.mp hi')).correct ha hS hn (hx (Nat.le_succ i))).2.2.2 v

/-- Both measurements approximate the number of actual half roots.
At least one cell is needed to exclude an undetected boundary root. -/
theorem integrated (ha : 0 < a) (hS : S 0 = 0) (hn : covers 1 N) (m : ℕ) (hm : 0 < m)
    (x δ : ℕ → ℝ) (k : ℕ → ℕ) (hx : Monotone x)
    (hd : ∀ i < m, Cell a S N (x i) (x (i+1)) (k i) (δ i)) (v : Bool) :
    let K := tail ha S 0 N
    |(∫ t in x 0..x m, signal v K t) - (roots K (x 0) (x m)).ncard| ≤
      ∑ i ∈ Finset.range m, δ i := by
  let K := tail ha S 0 N
  have count : (roots K (x 0) (x m)).Finite ∧
      (roots K (x 0) (x m)).ncard = ∑ i ∈ Finset.range m, k i := by
    induction m with
    | zero => omega
    | succ m ih =>
      obtain ⟨hf,hk,hinside,_⟩ :=
        (hd m (Nat.lt_succ_self _)).correct ha hS hn (hx (Nat.le_succ m))
      rw [Finset.sum_range_succ]
      by_cases hz : m = 0
      · subst m
        simpa using And.intro hf hk
      obtain ⟨hf',hk'⟩ := ih (by omega) fun i hi => hd i (Nat.lt_succ_of_lt hi)
      have he : roots K (x 0) (x (m+1)) =
          roots K (x 0) (x m) ∪ roots K (x m) (x (m+1)) := by
        ext y
        constructor
        · rintro ⟨⟨hl,hu⟩,hy⟩
          exact (le_total y (x m)).imp (fun h => ⟨⟨hl,h⟩,hy⟩) (fun h => ⟨⟨h,hu⟩,hy⟩)
        · rintro (⟨⟨hl,hu⟩,hy⟩|⟨⟨hl,hu⟩,hy⟩)
          · exact ⟨⟨hl,hu.trans (hx (Nat.le_succ _))⟩,hy⟩
          · exact ⟨⟨(hx (Nat.zero_le _)).trans hl,hu⟩,hy⟩
      have hd' : Disjoint (roots K (x 0) (x m)) (roots K (x m) (x (m+1))) :=
        Set.disjoint_left.mpr fun _ hy hy' => (not_lt.mpr hy.1.2) (hinside hy').1
      rw [he,Set.ncard_union_eq hd' hf' hf,hk']
      exact ⟨hf'.union hf,congrArg (_ + ·) hk⟩
  dsimp only
  rw [show (roots (tail ha S 0 N) (x 0) (x m)).ncard = _ from count.2]
  exact partition ha hS hn m x δ k hx hd v

assert_kernel_only integrated
assert_kernel_only Cell.correct
assert_kernel_only partition
end Block
end TetraStereo.Engine.RingSaddle.Profile
end
