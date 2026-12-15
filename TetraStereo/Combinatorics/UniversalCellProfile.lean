import TetraStereo.Combinatorics.UniversalCellTowerBasic
import TetraStereo.Combinatorics.UniversalQuantified

/-!
# Projecting a vertical sign profile

Only realizations of the requested final profile are projected.
Every prefix then automatically has a witness over each point of
the projected set. The other profiles need not have constant incidence.
-/
namespace TetraStereo.Combinatorics.Universal.Cell

def words : ℕ → List (List ℤ)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => [(-1)::w,0::w,1::w]

variable {σ : Type}

theorem words_complete (es : List (Expr (Option σ))) (z : Option σ → ℝ) :
    signs es z ∈ words es.length := by
  induction es with
  | nil => exact List.mem_singleton_self _
  | cons e es ih =>
    rw [List.length_cons,words,List.mem_flatMap]
    refine ⟨_,ih,?_⟩
    rcases sign_cases (e.eval z) with h|h|h <;> simp [signs,h]

def colour (e : Expr σ) (s : ℤ) : Formula σ :=
  if s = -1 then .lt e 0 else
  if s = 0 then .eq e 0 else
  if s = 1 then .lt 0 e else .bot

theorem colour_iff (e : Expr σ) (s : ℤ) (z : σ → ℝ) :
    (colour e s).Holds z ↔ sign (e.eval z) = s := by
  rcases lt_trichotomy (e.eval z) 0 with h|h|h
  · rw [sign_neg h]
    unfold colour
    split_ifs <;> simp_all [h.ne,h.not_gt]
    omega
  · rw [h,sign_zero]
    unfold colour
    split_ifs <;> simp_all
    omega
  · rw [sign_pos h]
    unfold colour
    split_ifs <;> simp_all [h.ne',h.not_gt]
    omega

def profile : List (Expr (Option σ)) → List ℤ → Formula (Option σ)
  | [], [] => .top
  | e::es, s::w => .and (colour e s) (profile es w)
  | _, _ => .bot

theorem profile_iff (es : List (Expr (Option σ))) (w : List ℤ) (z : Option σ → ℝ) :
    (profile es w).Holds z ↔ signs es z = w := by
  induction es generalizing w with
  | nil => cases w <;> simp [profile,signs]
  | cons e es ih =>
    cases w with
    | nil => simp [profile,signs]
    | cons s w =>
      rw [profile,Formula.Holds,colour_iff,ih]
      simp only [signs,List.map_cons,List.cons.injEq]

variable [DecidableEq σ]

def foot (r : σ) (f : Formula (Option σ)) (w : List ℤ) : Formula σ :=
  (eliminate none (.and f (profile (tower f) w))).rename (fun i => i.getD r)

theorem foot_iff (r : σ) (f : Formula (Option σ)) (w : List ℤ) (x : σ → ℝ) :
    (foot r f w).Holds x ↔ ∃ t, f.Holds (above x t) ∧ signs (tower f) (above x t) = w := by
  rw [foot,Formula.holds_rename,eliminate_iff]
  apply exists_congr
  intro t
  have h : Function.update (x ∘ fun i : Option σ => i.getD r) none t = above x t := by
    funext i
    cases i <;> simp [Function.comp]
  rw [h,Formula.Holds,profile_iff]

assert_kernel_only words_complete
assert_kernel_only profile_iff
assert_kernel_only foot_iff
end TetraStereo.Combinatorics.Universal.Cell
