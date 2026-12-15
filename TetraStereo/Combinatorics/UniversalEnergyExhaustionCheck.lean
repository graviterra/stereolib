import TetraStereo.Combinatorics.UniversalEnergyExhaustionSyntax
import TetraStereo.Combinatorics.UniversalEnergyChecked

/-!
# Exhausting a noncompact motion query

Each finite stage yields a Boolean answer to a compact restriction.
An affirmative answer persists at every larger stage. A negative answer
at one stage excludes motion only in that restriction. No termination
claim is made for a search for an affirmative answer.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.Exhaustion

open Set Metric Scale

variable {α : Type} [DecidableEq α] (D : Formula α) (p : Potential α)
  (a : ℚ) (xs : List α)

/-- No filler name exists in the empty coordinate space. There, an
admissible point has no excluded neighbors because it is the only point. -/
def clearance (n : ℕ) : Formula α :=
  match xs with
  | [] => .top
  | i :: is => gapF D p a (i :: is) id i (.rat (1/((n : ℚ)+1)))

def bound (n : ℕ) : Formula α :=
  .all xs fun i => .and (.le (.rat (-(n : ℚ))) (.var i)) (.le (.var i) (.rat n))

def stage (n : ℕ) : Formula α :=
  .and D (.and (bound xs n) (clearance D p a xs n))

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem clearance_iff (n : ℕ) (z : α → ℝ) (hz : z ∈ below D p a) :
    (clearance D p a xs n).Holds z ↔
      ∀ w ∈ closure (below D p a) \ below D p a, 1/((n : ℝ)+1) ≤ dist z w := by
  cases xs with
  | nil =>
    refine ⟨fun _ w hw => ?_,fun _ => trivial⟩
    have h : z = w := funext fun i => False.elim (List.not_mem_nil (full i))
    exact (hw.2 (h ▸ hz)).elim
  | cons i is =>
    rw [clearance,gapF_iff D p a _ full id i _ z (by simp only [Expr.eval]; positivity)]
    simp

omit [DecidableEq α] in
theorem bound_iff (n : ℕ) (z : α → ℝ) :
    (bound xs n).Holds z ↔ dist z 0 ≤ (n : ℝ) := by
  rw [dist_pi_le_iff (Nat.cast_nonneg n)]
  simp [bound,full,abs_le]

theorem below_stage (n : ℕ) :
    below (stage D p a xs n) p a = cut (below D p a) n := by
  ext z
  change (((D.Holds z ∧ (bound xs n).Holds z ∧ (clearance D p a xs n).Holds z) ∧
    p.Defined z) ∧ p.val z ≤ a) ↔ _
  rw [bound_iff xs full]
  constructor
  · rintro ⟨⟨⟨hd,hr,hg⟩,hp⟩,ha⟩
    have hz : z ∈ below D p a := ⟨⟨hd,hp⟩,ha⟩
    exact ⟨hz,hr,(clearance_iff D p a xs full n z hz).mp hg⟩
  rintro ⟨hz,hr,hg⟩
  exact ⟨⟨⟨hz.1.1,hr,(clearance_iff D p a xs full n z hz).mpr hg⟩,hz.1.2⟩,hz.2⟩

theorem compact_stage (n : ℕ) : IsCompact (below (stage D p a xs n) p a) := by
  rw [below_stage D p a xs full n]
  exact isCompact_cut _ _

variable (x y : α → ℚ)

def search (n : ℕ) : Option Bool :=
  (checkPathM (stage D p a xs n) p a xs full x y).out

theorem search_stage (n : ℕ) (b : Bool) :
    search D p a xs full x y n = some b ↔
      (b = true ↔ JoinedIn (cut (below D p a) n) (realPoint x) (realPoint y)) := by
  rw [search,checkPathM_some _ _ _ _ _ _ _ (compact_stage D p a xs full n),
    below_stage D p a xs full n]

theorem search_true_iff (n : ℕ) :
    search D p a xs full x y n = some true ↔
      JoinedIn (cut (below D p a) n) (realPoint x) (realPoint y) := by
  rw [search_stage]
  simp

theorem search_mono {m n : ℕ} (hm : search D p a xs full x y m = some true) (hle : m ≤ n) :
    search D p a xs full x y n = some true :=
  (search_true_iff ..).mpr (((search_true_iff ..).mp hm).mono (cut_mono _ hle))

theorem search_iff :
    (∃ n, search D p a xs full x y n = some true) ↔
      JoinedIn (core (below D p a)) (realPoint x) (realPoint y) := by
  simp_rw [search_true_iff,path_iff_cut]

theorem search_sound {n : ℕ} (hn : search D p a xs full x y n = some true) :
    JoinedIn (below D p a) (realPoint x) (realPoint y) :=
  ((search_true_iff ..).mp hn).mono fun _ h => h.1

theorem search_iff_of_locallyClosed (hl : IsLocallyClosed (below D p a)) :
    (∃ n, search D p a xs full x y n = some true) ↔
      JoinedIn (below D p a) (realPoint x) (realPoint y) := by
  rw [search_iff,core_eq_iff.mpr hl]

theorem search_iff_checked (hl : locallyClosedCheck D p a xs = true) :
    (∃ n, search D p a xs full x y n = some true) ↔
      JoinedIn (below D p a) (realPoint x) (realPoint y) :=
  search_iff_of_locallyClosed D p a xs full x y ((locallyClosedCheck_iff D p a xs full).mp hl)

assert_kernel_only below_stage
assert_kernel_only compact_stage
assert_kernel_only search_stage
assert_kernel_only search_mono
assert_kernel_only search_iff
assert_kernel_only search_sound
assert_kernel_only search_iff_of_locallyClosed
assert_kernel_only search_iff_checked

end TetraStereo.Combinatorics.Universal.Energy.Exhaustion
