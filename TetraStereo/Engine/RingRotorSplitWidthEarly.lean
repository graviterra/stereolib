import TetraStereo.Engine.RingRotorSplitWidthFirst

/-! # An arbitrary finite prefix of zero-width observations is harmless -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open Split Split.Storage

variable {x : ℕ → ℝ} {v K s : ℝ} {n M : ℕ} {f : C(Interval,ℝ)}

def loss (K : ℝ) (M : ℕ) := 2 * M * K

theorem early_node (h : Nodes x n v f) (hv : 0 < v) (hk : ∀ j, |x j| ≤ K)
    (hm : 1 ≤ M) (hn : M ≤ n+1) :
    ∃ i : Fin (n+1), M ≤ i.val+1 ∧
      level v n * peak f ≤ walkSum x (i.val+1) + loss K M := by
  have hK := (abs_nonneg _).trans (hk 0)
  obtain ⟨j,hj,ht⟩ := h.hit hv
  rcases le_or_gt M j with h₁|h₁
  · have he : j-1+1 = j := by omega
    refine ⟨⟨j-1,by omega⟩,by simp [he,h₁],?_⟩
    simp only [he]
    exact ht.trans (le_add_of_nonneg_right (by unfold loss; positivity))
  · have he : M-1+1 = M := by omega
    refine ⟨⟨M-1,by omega⟩,by simp [he],?_⟩
    simp only [he]
    have hh : (j:ℝ)*K ≤ M*K := mul_le_mul_of_nonneg_right (by exact_mod_cast h₁.le) hK
    unfold loss
    linarith [(abs_le.mp (walkSum_bound hk j)).2,(abs_le.mp (walkSum_bound hk M)).1]

/-- The upper bound may hold even when a few of the earliest summands vanish. -/
theorem opposite_panel {V : Fin (n+1) → ℝ} {a b B : ℝ}
    (h : Nodes x n v f) (hv : 0 < v) (hk : ∀ j, |x j| ≤ K)
    (hm : 1 ≤ M) (hn : M ≤ n+1) (hs : 0 ≤ s)
    (hu : ∀ i, 0 ≤ V i ∧ V i ≤ exp (-walkSum x (i.val+1)+a))
    (hl : ∀ i : Fin (n+1), M ≤ i.val+1 →
       exp (-walkSum x (i.val+1)-b-s*log ((i.val:ℝ)+1)) ≤ V i)
    (hc : a ≤ B) (hb : loss K M + b + s * log ((n:ℝ)+1) ≤ B) :
    Panel n V (level v n) B (peak (-f)) := by
  have he j : walkSum (-x) j = -(walkSum x j) := by simp [walkSum]
  constructor
  · intro i
    refine ⟨(hu i).1,(hu i).2.trans (exp_le_exp.mpr (add_le_add ?_ hc))⟩
    rw [← he]
    exact h.neg.upper hv _ (Nat.succ_le_of_lt i.isLt)
  · obtain ⟨i,hi,ht⟩ := early_node h.neg hv (fun j => by simpa using hk j) hm hn
    refine ⟨i,le_trans (exp_le_exp.mpr ?_) (hl i hi)⟩
    rw [he] at ht
    have hh : (i.val:ℝ)+1 ≤ (n:ℝ)+1 :=
      add_le_add (by exact_mod_cast Nat.le_of_lt_succ i.isLt) le_rfl
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hh) hs]

assert_kernel_only early_node
assert_kernel_only opposite_panel

end TetraStereo.Engine.RingSaddle.Width
