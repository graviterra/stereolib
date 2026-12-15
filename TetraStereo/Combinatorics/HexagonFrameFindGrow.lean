import TetraStereo.Combinatorics.HexagonCageCover
import Mathlib.Data.Fintype.Card

/-!
# Greedy closure under covered links

Each successful step adds at least one new label. Thus a budget equal
to the cardinality of the label set suffices even if the starting list
already has repeated labels. The final set contains every site that any
other legal traversal could have reached from the same starting set.
-/

namespace TetraStereo.Combinatorics.HexagonCage
variable {I : Type}
variable {G : I → I → Prop} {S T : List I} {ls pool : List (Link I)}

/-- No link from this pool can add a site. -/
def ClosedAt (pool : List (Link I)) (T : List I) : Prop :=
  ∀ l ∈ pool, l.src.sites ⊆ T → l.dst.sites ⊆ T

theorem extend_cons (l : Link I) (S : List I) (ls : List (Link I)) :
    extend S (l::ls) = extend (l.dst.sites ++ S) ls := rfl

theorem subset_extend (S : List I) (ls : List (Link I)) : S ⊆ extend S ls := by
  induction ls generalizing S with
  | nil => exact List.Subset.refl _
  | cons l ls ih => exact (List.subset_append_right _ S).trans (ih _)

theorem ClosedAt.bounds (h : ClosedAt pool T) (complete : ∀ l, Legal G l → l ∈ pool)
    (hr : Ready G S ls) (sub : S ⊆ T) : extend S ls ⊆ T := by
  induction ls generalizing S with
  | nil => exact sub
  | cons l ls ih =>
    rw [Ready] at hr
    exact ih hr.2.2 (List.append_subset.mpr
      ⟨h l (complete l hr.1) (hr.2.1.trans sub),sub⟩)

variable [DecidableEq I]

def useful (S : List I) (l : Link I) : Bool :=
  l.src.sites.all (fun x => decide (x ∈ S)) &&
    !(l.dst.sites.all (fun x => decide (x ∈ S)))

theorem useful_iff (S : List I) (l : Link I) :
    useful S l ↔ l.src.sites ⊆ S ∧ ¬ l.dst.sites ⊆ S := by
  simp only [useful, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    List.all_eq_true,decide_eq_true_eq,List.subset_def]

def grow (pool : List (Link I)) : ℕ → List I → List (Link I)
  | 0, _ => []
  | k+1, S =>
    match pool.find? (useful S) with
    | none => []
    | some l => l :: grow pool k (l.dst.sites ++ S)

theorem grow_ready (sound : ∀ l ∈ pool, Legal G l) (k : ℕ) (S : List I) :
    Ready G S (grow pool k S) := by
  induction k generalizing S with
  | zero => trivial
  | succ k ih =>
    rw [grow]
    split
    · trivial
    next l he =>
      rw [Ready]
      exact ⟨sound l (List.mem_of_find?_eq_some he),
        ((useful_iff S l).mp (List.find?_some he)).1,ih _⟩

theorem grow_length (pool : List (Link I)) (k : ℕ) (S : List I) :
    (grow pool k S).length ≤ k := by
  induction k generalizing S with
  | zero => exact le_rfl
  | succ k ih =>
    rw [grow]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

private theorem bigger {l : Link I} (h : useful S l) :
    S.toFinset.card < (l.dst.sites ++ S).toFinset.card := by
  apply Finset.card_lt_card
  refine ⟨?_,?_⟩
  · intro i hi
    exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hi))
  · intro he
    apply ((useful_iff S l).mp h).2
    intro i hi
    exact List.mem_toFinset.mp (he (List.mem_toFinset.mpr (List.mem_append_left _ hi)))

theorem grow_closed [Fintype I] {k : ℕ} (h : Fintype.card I ≤ S.toFinset.card+k) :
    ClosedAt pool (extend S (grow pool k S)) := by
  induction k generalizing S with
  | zero =>
    have e := S.toFinset.eq_univ_of_card (le_antisymm S.toFinset.card_le_univ h)
    intro l _ _ i _
    change i ∈ S
    rw [← List.mem_toFinset, e]
    exact Finset.mem_univ i
  | succ k ih =>
    rw [grow]
    split
    next he =>
      intro l hl hin
      change l.dst.sites ⊆ S
      by_contra hbad
      exact List.find?_eq_none.mp he l hl ((useful_iff _ _).mpr ⟨hin,hbad⟩)
    next l he =>
      have hh := bigger (List.find?_some he)
      apply ih (S := l.dst.sites ++ S)
      omega

assert_kernel_only ClosedAt.bounds
assert_kernel_only grow_ready
assert_kernel_only grow_length
assert_kernel_only grow_closed

end TetraStereo.Combinatorics.HexagonCage
