import TetraStereo.Combinatorics.UniversalDesignTable
import TetraStereo.Combinatorics.UniversalDesignPaths

/-!
# Maximum design tolerance for the entire observation table

The design may be manufactured anywhere in a closed box. For each
actual parameter tuple all the required answers must be correct, with
independent drawings as usual. The center is itself a design choice.
An attained first failure means that the corresponding size is unsafe.
-/
namespace TetraStereo.Combinatorics.Universal.Design.Tolerance
open Cell Energy.Scale Choice.Rate
variable {P X W : Type}

def Works (S : (P → ℝ) → Prop) (c : P → ℝ) (r : ℝ) :=
  ∀ u, (∀ i, |u i - c i| ≤ r) → S u

def Failed (S : (P → ℝ) → Prop) (r : ℝ) := 0 ≤ r ∧ ¬∃ c, Works S c r

theorem rational {S : (P → ℝ) → Prop} {c : P → ℝ} {r s : ℝ}
    (h : Works S c r) (lt : s < r) :
    ∃ q : P → ℚ, Works S (fun i => (q i : ℝ)) s := by
  choose q hq using fun i => exists_rat_btwn (show c i < c i + (r-s) by linarith)
  refine ⟨q,fun u hu => h u (fun i => ?_)⟩
  have a := abs_le.mp (hu i)
  have b := hq i
  rw [abs_le]
  constructor <;> linarith

theorem positive_iff (S : (P → ℝ) → Prop) :
    (∃ r : ℝ, 0 < r ∧ ∃ c, Works S c r) ↔
      ∃ s : ℚ, 0 < s ∧ ∃ q : P → ℚ, Works S (fun i => (q i : ℝ)) s := by
  constructor
  · rintro ⟨r,hr,c,h⟩
    obtain ⟨s,hs,e⟩ := exists_rat_btwn hr
    exact ⟨s,by exact_mod_cast hs,rational h e⟩
  rintro ⟨s,hs,q,h⟩
  exact ⟨s,by exact_mod_cast hs,_,h⟩

def wrong (ps : List P) (g : Formula P) : Formula (P ⊕ (P ⊕ Unit)) :=
  ((g.rename Sum.inl).not).and (.all ps fun i =>
    within (.sub (.var (.inl i)) (.var (.inr (.inl i)))) (.var (.inr (.inr ()))))

variable [DecidableEq P] (ps : List P) (g : Formula P)
def centers := (someF ps (.inr ()) (wrong ps g)).not
def failure : Formula Unit := .and (.le 0 (.var ())) (someF ps () (centers ps g)).not
variable {ps} (hp : ∀ i, i ∈ ps)
include hp

theorem centers_iff (c : P → ℝ) (r : ℝ) :
    (centers ps g).Holds (Sum.elim c (fun _ => r)) ↔ Works (fun u => g.Holds u) c r := by
  simp only [centers,Formula.Holds,someF_iff _ hp,wrong,Formula.holds_rename,
    Formula.holds_all,within_iff,hp,true_implies,Expr.eval,Sum.elim_inl,Sum.elim_inr,
    Works,not_exists]
  exact forall_congr' fun u => by
    change (¬(¬g.Holds u ∧ ∀ i, |u i - c i| ≤ r)) ↔ _
    tauto

theorem failure_iff (r : ℝ) :
    r ∈ ray (failure ps g) ↔ Failed (fun u => g.Holds u) r := by
  simp only [failure,ray,Set.mem_setOf_eq,Formula.Holds,Expr.eval_ofNat,Nat.cast_zero,
    someF_iff _ hp,centers_iff g hp,Failed]
  rfl

theorem classify_spec :
    Answer {r | Failed (fun u => g.Holds u) r}
      (classify (failure ps g)) (rootCode (failure ps g)) := by
  have e : {r | Failed (fun u => g.Holds u) r} = ray (failure ps g) :=
    Set.ext fun r => (failure_iff g hp r).symm
  rw [e]
  apply threshold_of
  · intro r s le
    rw [failure_iff g hp,failure_iff g hp]
    exact fun h => ⟨h.1.trans le,fun ⟨c,hc⟩ =>
      h.2 ⟨c,fun u hu => hc u (fun i => (hu i).trans le)⟩⟩
  exact ⟨0,fun _ h => ((failure_iff g hp _).mp h).1⟩

theorem inverse [DecidableEq X] {xs : List X} {ws : List W}
    (hx : ∀ i, i ∈ xs) (hw : ∀ i, i ∈ ws)
    (F : Family X P W) (D : Formula P) (T : Table W) :
    let f := failure ps (region xs ps ws F D T)
    Answer {r | Failed (fits F D T) r} (classify f) (rootCode f) := by
  simpa only [region_iff F D T hx hp hw] using classify_spec (region xs ps ws F D T) hp

assert_kernel_only rational
assert_kernel_only positive_iff
assert_kernel_only centers_iff
assert_kernel_only failure_iff
assert_kernel_only classify_spec
assert_kernel_only inverse
end TetraStereo.Combinatorics.Universal.Design.Tolerance
