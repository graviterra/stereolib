import TetraStereo.Combinatorics.UniversalChoiceDualSearchForall
import TetraStereo.Combinatorics.UniversalChoiceDualWeights
import TetraStereo.Combinatorics.UniversalChoiceProgram

/-!
# Extracting dimension-independent distance controls with a prescribed budget

The quantifiers are ∃ weights, ∀ scalar positions. The nominal target
value includes the requested sign. The algorithm returns an algebraic
root code per distinct measured label and verifies the coefficients
jointly. A negative result excludes even arbitrary real coefficients
for this budget and nominal condition.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Dual

variable {I M α : Type}
variable [DecidableEq I] [DecidableEq M]

def controlFormula (atoms : List I) (ms : List M) (edges : M → I × I) (target : I × I)
    (s : ℚ) (a : M → ℚ) (b K : ℚ) : Formula M :=
  .and (.eq (addRows (fun m => .var m * .rat (a m)) ms.dedup) (.rat b))
    (.and (budget ms.dedup (.rat K)) (test atoms ms edges target s))

def search (atoms : List I) (ms : List M) (edges : M → I × I) (target : I × I)
    (s : ℚ) (a : M → ℚ) (b K : ℚ) : Option (Record M) :=
  extract ms.dedup (controlFormula atoms ms edges target s a b K)

def replay (atoms : List I) (ms : List M) (edges : M → I × I) (target : I × I)
    (s : ℚ) (a : M → ℚ) (b K : ℚ) (r : Record M) : Bool :=
  verify ms.dedup (controlFormula atoms ms edges target s a b K) r

variable [Fintype M] {atoms : List I} {ms : List M}
  (hi : ∀ i, i ∈ atoms) (hm : ∀ m, m ∈ ms)

include hi hm

theorem controlFormula_iff (edges : M → I × I) (target : I × I)
    (s : ℚ) (a : M → ℚ) (b K : ℚ) (w : M → ℝ) :
    (controlFormula atoms ms edges target s a b K).Holds w ↔
      Controls edges target s (fun m => (a m:ℝ)) b K w := by
  rw [controlFormula,Formula.Holds,nominal_iff hm,Formula.Holds,
    budget_distinct hm,test_iff hi hm]
  rfl

theorem search_none (edges : M → I × I) (target : I × I)
    (s : ℚ) (a : M → ℚ) (b K : ℚ) :
    search atoms ms edges target s a b K = none ↔
      ¬∃ w, Controls edges target s (fun m => (a m:ℝ)) b K w := by
  have full (m : M) : m ∈ ms.dedup := List.mem_dedup.mpr (hm m)
  simp only [search,extract_none full,Formula.Sat,controlFormula_iff hi hm]

theorem replay_iff (edges : M → I × I) (target : I × I)
    (s : ℚ) (a : M → ℚ) (b K : ℚ) (r : Record M) :
    replay atoms ms edges target s a b K r = true ↔
      r.map Prod.fst = ms.dedup ∧ ∃ w, States r w ∧
        Controls edges target s (fun m => (a m:ℝ)) b K w := by
  have full (m : M) : m ∈ ms.dedup := List.mem_dedup.mpr (hm m)
  simp only [replay,verify_iff full,controlFormula_iff hi hm]

variable {edges : M → I × I} {target : I × I} {s : ℚ} {a : M → ℚ}
  {b K : ℚ} {r : Record M}

theorem search_some (h : search atoms ms edges target s a b K = some r) :
    replay atoms ms edges target s a b K r = true ∧ (∃! w, States r w) ∧
      ∀ w, States r w → Controls edges target s (fun m => (a m:ℝ)) b K w ∧
        ∀ m, IsAlgebraic ℚ (w m) := by
  have full (m : M) : m ∈ ms.dedup := List.mem_dedup.mpr (hm m)
  have ok := extract_verified full (f := controlFormula atoms ms edges target s a b K) h
  obtain ⟨uniq,sat⟩ := verified full ok
  have tags := ((verify_iff full _ _).mp ok).1
  refine ⟨ok,uniq,fun w hw => ⟨?_,hw.algebraic (by rwa [tags])⟩⟩
  exact (controlFormula_iff hi hm _ _ _ _ _ _ _).mp (sat w hw)

theorem search_exists (edges : M → I × I) (target : I × I)
    (s : ℚ) (a : M → ℚ) (b K : ℚ) :
    (∃ r, search atoms ms edges target s a b K = some r) ↔
      ∃ w, Controls edges target s (fun m => (a m:ℝ)) b K w := by
  rw [← Option.ne_none_iff_exists',ne_eq,search_none hi hm,not_not]

assert_kernel_only controlFormula_iff
assert_kernel_only search_none
assert_kernel_only replay_iff
assert_kernel_only search_some
assert_kernel_only search_exists

end TetraStereo.Combinatorics.Universal.Choice.Dual
