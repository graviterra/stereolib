import TetraStereo.Combinatorics.UniversalChoicePath
import TetraStereo.Combinatorics.UniversalCellThreshold

/-! # Best local error constants in the actual spatial model

An observation is its signed deviation from the nominal value. For
every sufficiently small tolerance, test every admissible placement.
The neighbourhood is in measurement space. It need not be bounded
in position space. A failed multiplier must fail at arbitrarily small
tolerances. The infimum itself need not work on any neighbourhood.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Rate
open Cell Energy.Scale Set
variable {α : Type}

def Works (f : Formula α) (es : List (Expr α)) (y : Expr α) (K : ℝ) :=
  0 ≤ K ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 ≤ ε → ε < ρ → ∀ x, f.Holds x →
    (∀ e ∈ es, |e.eval x| ≤ ε) → |y.eval x| ≤ K*ε

abbrev Params := Unit ⊕ Unit ⊕ Unit
def noise : Params := .inl ()
def radius : Params := .inr (.inl ())
def factor : Params := .inr (.inr ())

def within (e b : Expr α) : Formula α := .and (.le (0-b) e) (.le e b)

theorem within_iff (e b : Expr α) (x : α → ℝ) :
    (within e b).Holds x ↔ |e.eval x| ≤ b.eval x := by
  simp [within,abs_le]

def request (f : Formula α) (es : List (Expr α)) (y : Expr α) : Formula (α ⊕ Params) :=
  let eps := Expr.var (Sum.inr noise)
  let tests := Formula.all es (fun e => within (e.rename Sum.inl) eps)
  ((f.rename Sum.inl).and tests).imp
    (within (y.rename Sum.inl) (.var (Sum.inr factor) * eps))

def atScale (g : Formula Params) : Formula Params :=
  ((Formula.le 0 (.var noise)).and (.lt (.var noise) (.var radius))).imp g

def admit (g : Formula Params) : Formula Unit :=
  let allSmall := everyF [()] (.inl ()) (atScale g)
  let near := someF [()] () (.and (.lt 0 (.var (.inl ()))) allSmall)
  .and (.le 0 (.var ())) near

variable [DecidableEq α] {xs : List α}
def rates (xs : List α) (f : Formula α) (es : List (Expr α)) (y : Expr α) :=
  admit (everyF xs noise (request f es y))

theorem rates_iff (full : ∀ i, i ∈ xs) (f : Formula α) (es : List (Expr α)) (y : Expr α)
    (K : ℝ) : K ∈ ray (rates xs f es y) ↔ Works f es y K := by
  simp only [rates,ray,mem_setOf_eq,admit,Formula.Holds,someF_iff _ (by simp : ∀ i, i ∈ [()]),
    everyF_iff _ (by simp : ∀ i, i ∈ [()]),atScale,Formula.holds_imp,everyF_iff _ full,
    request,Formula.holds_rename,Formula.holds_all,within_iff,Expr.eval_rename,Expr.eval,
    noise,radius,factor,Sum.elim_inl,Sum.elim_inr,Rat.cast_zero,Nat.cast_zero]
  constructor
  · rintro ⟨hk,r,hr,h⟩
    exact ⟨hk,r (),hr,fun ε he lt x hx all => h (fun _ => ε) ⟨he,lt⟩ x ⟨hx,all⟩⟩
  rintro ⟨hk,r,hr,h⟩
  exact ⟨hk,fun _ => r,hr,fun ε he x hx => h (ε ()) he.1 he.2 x hx.1 hx.2⟩

theorem rates_up (full : ∀ i, i ∈ xs) (f : Formula α) (es : List (Expr α)) (y : Expr α) :
    Upward (rates xs f es y) := by
  intro k l le h
  obtain ⟨hk,r,hr,a⟩ := (rates_iff full _ _ _ _).mp h
  exact (rates_iff full _ _ _ _).mpr ⟨hk.trans le,r,hr,fun ε he lt x hx m =>
    (a ε he lt x hx m).trans (mul_le_mul_of_nonneg_right le he)⟩

theorem rates_bdd (full : ∀ i, i ∈ xs) (f : Formula α) (es : List (Expr α)) (y : Expr α) :
    BddBelow (ray (rates xs f es y)) :=
  ⟨0,fun _ h => ((rates_iff full _ _ _ _).mp h).1⟩

def optimum (xs : List α) (f : Formula α) (es : List (Expr α)) (y : Expr α) :=
  let g := rates xs f es y
  (classify g,rootCode g)

def Answer (S : Set ℝ) (tag : Threshold) (code : RootCode) :=
  match tag with
  | .unreachable => S = ∅
  | .attained => ∃ k, Represents code k ∧ S = Ici k
  | .unattained => ∃ k, Represents code k ∧ S = Ioi k

private theorem answer_spec (g : Formula Unit) (up : Upward g) (hb : BddBelow (ray g)) :
    Answer (ray g) (classify g) (rootCode g) := by
  cases h : classify g with
  | unreachable => exact (classify_unreachable_iff _).mp h
  | attained =>
    have m := (classify_attained_iff_mem g up hb).mp h
    exact ⟨_,rootCode_spec g up ⟨_,m⟩ hb,(classify_attained_iff g up hb).mp h⟩
  | unattained =>
    have m := (classify_unattained_iff_notMem g up hb).mp h
    exact ⟨_,rootCode_spec g up m.1 hb,(classify_unattained_iff g up hb).mp h⟩

theorem optimum_spec (full : ∀ i, i ∈ xs) (f : Formula α) (es : List (Expr α)) (y : Expr α) :
    Answer {K | Works f es y K} (optimum xs f es y).1 (optimum xs f es y).2 := by
  have e : {K | Works f es y K} = ray (rates xs f es y) :=
    Set.ext fun K => (rates_iff full f es y K).symm
  simp only [e,optimum]
  exact answer_spec _ (rates_up full _ _ _) (rates_bdd full _ _ _)

assert_kernel_only within_iff
assert_kernel_only rates_iff
assert_kernel_only rates_up
assert_kernel_only rates_bdd
assert_kernel_only optimum_spec
end TetraStereo.Combinatorics.Universal.Choice.Rate
