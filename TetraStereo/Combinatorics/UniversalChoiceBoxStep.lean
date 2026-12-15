import TetraStereo.Combinatorics.UniversalChoiceBoxBound

/-!
# Comparison of an indexed real root against a rational

Build the signed rank-query tree once and evaluate only its guards
at each midpoint. Even at a repeated root the rank counts just strictly
smaller roots. Equality therefore keeps the right-hand half.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell

abbrev Bracket := ℚ × ℚ

def atQ (v : ℚ) : Branch Unit ℤ → ℤ
  | .leaf k => k
  | .fork g l r => if g.check (fun _ => v) then atQ v l else atQ v r

theorem atQ_eq (v : ℚ) (q : Branch Unit ℤ) :
    atQ v q = q.read (fun _ => (v:ℝ)) := by
  classical
  induction q with
  | leaf => rfl
  | fork guard l r ih ik =>
    simp only [atQ,Formula.check_iff,Branch.read,ih,ik]

def before (t : Branch Unit ℤ) (j : ℕ) (v : ℚ) :=
  decide (4*(j:ℤ) < atQ v t)

theorem before_rank (p : List ℚ) (j : ℕ) (v : ℚ) :
    before (rankQuery p) j v = true ↔ j < rootRank p v := by
  rw [before,decide_eq_true_eq,atQ_eq,rankQuery_spec]
  omega

theorem rank_mono (p : List ℚ) {a b : ℝ} (le : a ≤ b) :
    rootRank p a ≤ rootRank p b := by
  apply Finset.card_le_card
  intro z hz
  obtain ⟨r,l⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨r,l.trans_le le⟩

variable {c : RootCode} {x : ℝ}

theorem before_iff (h : Represents c x) (v : ℚ) :
    before (rankQuery c.1) c.2 v = true ↔ x < (v:ℝ) := by
  rw [before_rank,← h.2]
  exact ⟨fun lt => lt_of_not_ge (fun le => lt.not_ge (rank_mono _ le)),rootRank_lt h.1⟩

def midQ (b : Bracket) := (b.1 + b.2)/2

def half (t : Branch Unit ℤ) (j : ℕ) (b : Bracket) : Bracket :=
  let m := midQ b
  if before t j m then (b.1,m) else (m,b.2)

def InBox (x : ℝ) (b : Bracket) := (b.1:ℝ) ≤ x ∧ x < (b.2:ℝ)

theorem half_spec (h : Represents c x) {b : Bracket} (hb : InBox x b) :
    InBox x (half (rankQuery c.1) c.2 b) := by
  rw [half]
  simp only [before_iff h]
  split
  · exact ⟨hb.1,‹_›⟩
  exact ⟨le_of_not_gt ‹_›,hb.2⟩

def shrink (t : Branch Unit ℤ) (j : ℕ) (b : Bracket) : ℕ → Bracket
  | 0 => b
  | n+1 => half t j (shrink t j b n)

theorem shrink_spec (h : Represents c x) {b : Bracket} (hb : InBox x b) (k : ℕ) :
    InBox x (shrink (rankQuery c.1) c.2 b k) := by
  induction k with
  | zero => exact hb
  | succ _ ih => exact half_spec h ih

def width (b : Bracket) := b.2 - b.1

theorem width_half (t : Branch Unit ℤ) (j : ℕ) (b : Bracket) :
    width (half t j b) = width b / 2 := by
  simp only [half,width,midQ]
  split <;> dsimp <;> ring

theorem width_shrink (t : Branch Unit ℤ) (j : ℕ) (b : Bracket) (k : ℕ) :
    width (shrink t j b k) = width b / 2^k := by
  induction k with
  | zero => simp [shrink]
  | succ k ih => rw [shrink,width_half,ih,pow_succ]; ring

assert_kernel_only atQ_eq
assert_kernel_only before_rank
assert_kernel_only before_iff
assert_kernel_only half_spec
assert_kernel_only shrink_spec
assert_kernel_only width_shrink

end TetraStereo.Combinatorics.Universal.Choice
