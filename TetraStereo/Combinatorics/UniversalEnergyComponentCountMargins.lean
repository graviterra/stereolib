import TetraStereo.Combinatorics.UniversalEnergyTopology
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Closed approximations of arbitrary Boolean conditions

Move negations through the formula once. A strict comparison becomes
a weak comparison with a common positive margin. The resulting sets
are closed, grow when the margin decreases, and eventually contain
every point of the original condition. The conversion does not expand
to disjunctive normal form.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.ComponentCount

open Filter Topology

variable {γ σ : Type}

inductive Positive (γ : Type) where
  | weak (a b : Expr γ)
  | strict (a b : Expr γ)
  | both (f g : Positive γ)
  | either (f g : Positive γ)

def positive : Formula γ → Bool → Positive γ
  | .top, true | .bot, false => .weak 0 0
  | .bot, true | .top, false => .strict 0 0
  | .lt a b, true | .le b a, false => .strict a b
  | .le a b, true | .lt b a, false => .weak a b
  | .eq a b, true => .both (.weak a b) (.weak b a)
  | .eq a b, false => .either (.strict a b) (.strict b a)
  | .and f g, true => .both (positive f true) (positive g true)
  | .and f g, false => .either (positive f false) (positive g false)
  | .or f g, true => .either (positive f true) (positive g true)
  | .or f g, false => .both (positive f false) (positive g false)
  | .not f, t => positive f (!t)

namespace Positive

def Holds (x : γ → ℝ) : Positive γ → Prop
  | .weak a b => a.eval x ≤ b.eval x
  | .strict a b => a.eval x < b.eval x
  | .both f g => f.Holds x ∧ g.Holds x
  | .either f g => f.Holds x ∨ g.Holds x

theorem positive_iff (F : Formula γ) (t : Bool) (x : γ → ℝ) :
    (positive F t).Holds x ↔ if t then F.Holds x else ¬ F.Holds x := by
  induction F generalizing t with
  | eq a b =>
    cases t
    · simp only [positive,Holds,Formula.Holds,Bool.false_eq_true,↓reduceIte]
      exact ⟨fun h => h.elim (fun l => l.ne) (fun r => r.ne'),lt_or_gt_of_ne⟩
    simp [positive,Holds,le_antisymm_iff]
  | and f g l r | or f g l r =>
    cases t <;> simp [positive,Holds,l,r] <;> tauto
  | not f ih => cases t <;> simp [positive,ih]
  | _ => cases t <;> simp [positive,Holds]

def marginF (j : γ → σ) (r : σ) : Positive γ → Formula σ
  | .weak a b => .le (a.rename j) (b.rename j)
  | .strict a b => .le (a.rename j + .var r) (b.rename j)
  | .both f g => .and (f.marginF j r) (g.marginF j r)
  | .either f g => .or (f.marginF j r) (g.marginF j r)

def safe (x : γ → ℝ) (r : ℝ) : Positive γ → Prop
  | .weak a b => a.eval x ≤ b.eval x
  | .strict a b => a.eval x + r ≤ b.eval x
  | .both f g => f.safe x r ∧ g.safe x r
  | .either f g => f.safe x r ∨ g.safe x r

theorem marginF_iff (P : Positive γ) (j : γ → σ) (r : σ) (ρ : σ → ℝ) :
    (P.marginF j r).Holds ρ ↔ P.safe (ρ ∘ j) (ρ r) := by
  induction P with
  | weak | strict => simp [marginF,safe,Expr.eval_rename]
  | both _ _ l r | either _ _ l r => simp [marginF,safe,l,r]

theorem safe_closed (P : Positive γ) (r : ℝ) : IsClosed {x | P.safe x r} := by
  induction P with
  | weak a b => exact isClosed_le (continuous_eval a) (continuous_eval b)
  | strict a b => exact isClosed_le ((continuous_eval a).add continuous_const) (continuous_eval b)
  | both _ _ l h => exact l.inter h
  | either _ _ l h => exact l.union h

theorem safe_mono (P : Positive γ) (x : γ → ℝ) {s r : ℝ} (h : s ≤ r) :
    P.safe x r → P.safe x s := by
  induction P with
  | weak => exact id
  | strict => exact fun hk => (add_le_add_right h _).trans hk
  | both _ _ l q => exact And.imp l q
  | either _ _ l q => exact Or.imp l q

theorem safe_implies (P : Positive γ) (x : γ → ℝ) {r : ℝ} (h : 0 < r) :
    P.safe x r → P.Holds x := by
  induction P with
  | weak => exact id
  | strict => exact fun hk => (lt_add_of_pos_right _ h).trans_le hk
  | both _ _ l q => exact And.imp l q
  | either _ _ l q => exact Or.imp l q

theorem eventually_safe (P : Positive γ) (x : γ → ℝ) (hx : P.Holds x) :
    ∀ᶠ n : ℕ in atTop, P.safe x (1 / ((n:ℝ) + 1)) := by
  induction P with
  | weak => exact Eventually.of_forall fun _ => hx
  | strict a b =>
    have h : 0 < b.eval x - a.eval x := sub_pos.mpr hx
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h)]
      with n hn
    exact (add_le_of_le_sub_left hn.le)
  | both _ _ l r => exact (l hx.1).and (r hx.2)
  | either _ _ l r =>
    rcases hx with h|h
    · exact (l h).mono fun _ hn => Or.inl hn
    exact (r h).mono fun _ hn => Or.inr hn

end Positive

assert_kernel_only Positive.positive_iff
assert_kernel_only Positive.marginF_iff
assert_kernel_only Positive.safe_closed
assert_kernel_only Positive.safe_mono
assert_kernel_only Positive.safe_implies
assert_kernel_only Positive.eventually_safe

end TetraStereo.Combinatorics.Universal.Energy.ComponentCount
