import TetraStereo.Combinatorics.UniversalQuery

/-!
# One root test for all equalities in a conjunction

The sum of the squares of the equality polynomials vanishes precisely
where every equality holds. Its distinct real roots are therefore enough
to test all remaining strict signs. If the sum vanishes identically after
specialization, only the residual signs need the interval witness test.
The root tally is constructed once, outside the branching sign test.
-/

namespace TetraStereo.Combinatorics.Universal

open Polynomial

variable {α : Type}

def squares : Conditions α → UP α
  | [] => []
  | (p,k)::ps =>
      if k = 0 then UP.plus (UP.times p p) (squares ps) else squares ps

def strictRows : Conditions α → Conditions α
  | [] => []
  | (p,k)::ps => if k = 0 then strictRows ps else (p,k) :: strictRows ps

theorem strictRows_mem (t : UP α × ℤ) (ps : Conditions α) :
    t ∈ strictRows ps ↔ t ∈ ps ∧ t.2 ≠ 0 := by
  induction ps with
  | nil => simp [strictRows]
  | cons a ps ih =>
    obtain ⟨p,k⟩ := a
    rw [strictRows]
    split <;> simp only [List.mem_cons,ih] <;> grind

theorem strictRows_nil (ps : Conditions α) (h : ∀ t ∈ ps, t.2 = 0) : strictRows ps = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  have he := (strictRows_mem t ps).mp ht
  exact he.2 (h t he.1)

theorem squares_nonneg (ρ : α → ℝ) (ps : Conditions α) (x : ℝ) :
    0 ≤ (UP.spec ρ (squares ps)).eval x := by
  induction ps with
  | nil => simp [squares]
  | cons a ps ih =>
    obtain ⟨p,k⟩ := a
    rw [squares]
    split
    · rw [UP.spec_plus,UP.spec_times,eval_add,eval_mul]
      exact add_nonneg (mul_self_nonneg _) ih
    exact ih

theorem squares_iff (ρ : α → ℝ) (ps : Conditions α) (x : ℝ) :
    matchAt ρ ps x ↔
      (UP.spec ρ (squares ps)).eval x = 0 ∧ matchAt ρ (strictRows ps) x := by
  induction ps with
  | nil => simp [matchAt,squares,strictRows]
  | cons a ps ih =>
    obtain ⟨p,k⟩ := a
    have step (as : Conditions α) :
        matchAt ρ ((p,k)::as) x ↔
        sign ((UP.spec ρ p).eval x) = k ∧ matchAt ρ as x := by simp [matchAt]
    rw [step,ih,squares,strictRows]
    by_cases hz : k = 0
    · subst k
      rw [if_pos rfl,if_pos rfl,UP.spec_plus,UP.spec_times,eval_add,eval_mul,sign_eq_zero,
        add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (squares_nonneg ρ ps x),
        mul_self_eq_zero]
      exact and_assoc.symm
    rw [if_neg hz,if_neg hz,step]
    tauto

def residualWitness (ps : Conditions α) : Formula α :=
  if ps.isEmpty then .top else witness ps

theorem residualWitness_iff (ρ : α → ℝ) (ps : Conditions α) :
    (residualWitness ps).Holds ρ ↔ ∃ x, matchAt ρ ps x := by
  cases ps with
  | nil => simp [residualWitness,matchAt]
  | cons a ps => exact witness_iff ρ (a::ps)

/-- A static sign takes just the chosen branch. A symbolic sign emits
one shared zero test and one copy of each continuation, regardless of
the number of leaves in the sign tree. -/
def pivotGuard (u : Branch α ℤ) (yes no : Unit → Formula α) : Formula α :=
  match u with
  | .leaf s => if s = 0 then yes () else no ()
  | .fork .. =>
    let z := u.choose fun s => if s = 0 then .top else .bot
    .or (.and z (yes ())) (.and (.not z) (no ()))

theorem pivotGuard_iff (ρ : α → ℝ) (u : Branch α ℤ) (yes no : Unit → Formula α) :
    (pivotGuard u yes no).Holds ρ ↔
      (u.read ρ = 0 ∧ (yes ()).Holds ρ) ∨ (u.read ρ ≠ 0 ∧ (no ()).Holds ρ) := by
  have h : (u.choose fun s => if s = 0 then .top else .bot).Holds ρ ↔ u.read ρ = 0 := by
    rw [Branch.holds_choose]
    split <;> simp_all
  cases u with
  | leaf s => by_cases hs : s = 0 <;> simp [pivotGuard,hs]
  | fork g l r => simp only [pivotGuard,Formula.Holds,h,ne_eq]

def pivot (ps : Conditions α) : Formula α :=
  let f := squares ps
  let rs := strictRows ps
  pivotGuard (UP.endSign f true) (fun _ => residualWitness rs)
    (fun _ => rootMatch (rootQuery f) rs)

theorem pivot_iff (ρ : α → ℝ) (ps : Conditions α) :
    (pivot ps).Holds ρ ↔ ∃ x, matchAt ρ ps x := by
  simp only [pivot,pivotGuard_iff,UP.read_endSign,infinitySign,if_true,mul_one,ne_eq,
    sign_eq_zero,leadingCoeff_eq_zero,residualWitness_iff,
    rootMatch_iff ρ _ _ (read_rootQuery ρ _)]
  by_cases h : UP.spec ρ (squares ps) = 0
  · simp only [h,not_true_eq_false,false_and,or_false,true_and]
    exact exists_congr (fun x => by rw [squares_iff ρ ps,h,eval_zero,and_iff_right rfl])
  simp only [h,false_and,false_or,not_false_eq_true,true_and,Multiset.mem_toFinset,
    mem_roots h,IsRoot.def]
  exact exists_congr (fun x => (squares_iff ρ ps x).symm)

theorem pivot_witness_iff (ρ : α → ℝ) (ps : Conditions α) :
    (pivot ps).Holds ρ ↔ (witness ps).Holds ρ := by
  rw [pivot_iff,witness_iff]

/-- For a pure equality row, the only query on the nonzero branch
counts the distinct real roots of the sum of squares. -/
theorem pivot_equalities (ps : Conditions α) (h : ∀ t ∈ ps, t.2 = 0) :
    pivot ps =
      let f := squares ps
      pivotGuard (UP.endSign f true) (fun _ => .top)
        (fun _ => (rootQuery f [1]).choose (fun k => if 0 < k then .top else .bot)) := by
  simp only [pivot,strictRows_nil ps h]
  rfl

assert_kernel_only squares_iff
assert_kernel_only pivot_iff
assert_kernel_only pivot_witness_iff
assert_kernel_only pivot_equalities

end TetraStereo.Combinatorics.Universal
