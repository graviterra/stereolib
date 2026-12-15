import TetraStereo.Combinatorics.UniversalCellAlgebraic

/-!
# Exact real root codes from signed queries

A code is a rational coefficient list and a zero-based index among
the distinct real roots in increasing order. The rank query evaluates
a single sign-pattern tally: the sign of a − X must be positive.
Repeated roots are counted once. No square-free normalization is needed.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Polynomial

abbrev RootCode := List ℚ × ℕ

noncomputable def realRoots (q : List ℚ) : Finset ℝ :=
  ((readCoeffs q).map (algebraMap ℚ ℝ)).roots.toFinset

noncomputable def rootRank (q : List ℚ) (a : ℝ) : ℕ :=
  ((realRoots q).filter fun t => t < a).card

/-- The real number selected by a code. A zero polynomial has no
valid code, and neither does a root index beyond the last real root. -/
def Represents (c : RootCode) (a : ℝ) : Prop := a ∈ realRoots c.1 ∧ rootRank c.1 a = c.2

theorem mem_realRoots (q : List ℚ) (a : ℝ) :
    a ∈ realRoots q ↔ readCoeffs q ≠ 0 ∧ aeval a (readCoeffs q) = 0 := by
  rw [realRoots,Multiset.mem_toFinset]
  by_cases h : readCoeffs q = 0
  · simp [h]
  rw [mem_roots (map_ne_zero h),IsRoot,eval_map_algebraMap,and_iff_right h]

theorem rootRank_lt {q : List ℚ} {a b : ℝ} (ha : a ∈ realRoots q) (lt : a < b) :
    rootRank q a < rootRank q b := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    obtain ⟨hr,hl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hr,hl.trans lt⟩
  intro sub
  exact lt_irrefl a (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨ha,lt⟩))).2

theorem Represents.unique {c : RootCode} {a b : ℝ}
    (ha : Represents c a) (hb : Represents c b) : a = b := by
  have e := ha.2.trans hb.2.symm
  rcases lt_trichotomy a b with lt|eq|gt
  · exact ((rootRank_lt ha.1 lt).ne e).elim
  · exact eq
  exact ((rootRank_lt hb.1 gt).ne e.symm).elim

theorem Represents.algebraic {c : RootCode} {a : ℝ} (ha : Represents c a) :
    IsAlgebraic ℚ a :=
  ⟨_,(mem_realRoots _ _).mp ha.1⟩

def rankQuery (q : List ℚ) : Branch Unit ℤ :=
  tally (rootQuery (q.map Expr.rat)) [1] [([.var (),-1],1)]

theorem rational_spec (q : List ℚ) (a : ℝ) :
    UP.spec (fun _ : Unit => a) (q.map Expr.rat) = (readCoeffs q).map (algebraMap ℚ ℝ) := by
  induction q with
  | nil => simp [readCoeffs]
  | cons x q ih => simp [readCoeffs,ih]

private theorem smaller (a x : ℝ) :
    matchAt (fun _ : Unit => a) [([.var (),-1],1)] x ↔ x < a := by
  have pos (u : ℝ) : sign u = 1 ↔ 0 < u := by
    rcases lt_trichotomy u 0 with l|e|g
    · simp [sign_neg l,not_lt.mpr l.le]
    · simp [e]
    simp [sign_pos g,g]
  simp [matchAt,pos]

/-- The factor four comes from doubled pole indices and the doubled
indicator function for a positive sign. -/
theorem rankQuery_spec (q : List ℚ) (a : ℝ) :
    (rankQuery q).read (fun _ => a) = 4 * (rootRank q a : ℤ) := by
  classical
  rw [rankQuery,read_tally _ _ _ (read_rootQuery _ _),rational_spec]
  have e (x : ℝ) : weight (fun _ : Unit => a) x [1] [([.var (),-1],1)] =
      if x < a then (1:ℤ) else 0 := by simp [weight,smaller]
  simp [e,rootRank,realRoots]

assert_kernel_only mem_realRoots
assert_kernel_only Represents.unique
assert_kernel_only Represents.algebraic
assert_kernel_only rankQuery_spec

end TetraStereo.Combinatorics.Universal.Cell
