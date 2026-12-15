import TetraStereo.Combinatorics.UniversalNoiseReadings
import TetraStereo.Combinatorics.UniversalChoiceRateMeter

/-!
# Compiling a bound on the number of failed observations

The supplied enumeration contains each channel precisely once. A repeated
measurement is a distinct channel with its own failure budget incidence.
A single length pass supplies the remaining suffix count. As soon as all
remaining observations could fail, emit true without building either branch.
The cost is for construction of syntax, before elimination.
-/
namespace TetraStereo.Combinatorics.Universal.Noise
open HexagonCage.Runtime Work Cell Energy.Scale Set
variable {α ι : Type}

private def build (ok : ι → Formula α) : List ι → ℕ → ℕ → Formula α
  | [], _, _ => .top
  | i::is, 0, n => (ok i).and (build ok is 0 (n-1))
  | i::is, t+1, n => if n ≤ t+1 then .top else
      ((ok i).and (build ok is (t+1) (n-1))).or (build ok is t (n-1))

def budget (ok : ι → Formula α) (is : List ι) (t : ℕ) := build ok is t is.length

theorem budget_filter [DecidableEq ι] (ok : ι → Formula α) (x : α → ℝ)
    (bad : ι → Prop) [DecidablePred bad] (e : ∀ i, (ok i).Holds x ↔ ¬ bad i)
    (is : List ι) (nd : is.Nodup) (t : ℕ) :
    (budget ok is t).Holds x ↔ (is.toFinset.filter bad).card ≤ t := by
  unfold budget
  induction is generalizing t with
  | nil => simp [build]
  | cons i is ih =>
    obtain ⟨n,ns⟩ := List.nodup_cons.mp nd
    have nm : i ∉ is.toFinset.filter bad := by simp [n]
    have bound : (is.toFinset.filter bad).card ≤ is.length :=
      (Finset.card_filter_le _ _).trans (List.toFinset_card_le is)
    by_cases h : bad i <;> cases t <;>
      simp [build,ih ns,e,h,Finset.filter_insert,nm] <;>
      split <;> simp [ih ns,e,h] <;> omega

theorem budget_iff [Fintype ι] (ok : ι → Formula α) (x : α → ℝ)
    (bad : ι → Prop) [DecidablePred bad] (e : ∀ i, (ok i).Holds x ↔ ¬ bad i)
    {is : List ι} (full : ∀ i, i ∈ is) (nd : is.Nodup) (t : ℕ) :
    (budget ok is t).Holds x ↔ (Finset.univ.filter bad).card ≤ t := by
  classical
  have all : is.toFinset = Finset.univ := by ext i; simp [full]
  rw [budget_filter ok x bad e is nd t,all]

private def countM : List ι → Meter ℕ
  | [] => unitOp 0
  | _::is => (countM is).localOp Nat.succ

private theorem count_spec (is : List ι) : countM is = ⟨is.length,is.length+1⟩ := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [countM,ih]; rfl

private def buildM (ok : ι → Meter (Formula α)) : List ι → ℕ → ℕ → Meter (Formula α)
  | [], _, _ => unitOp .top
  | i::is, 0, n => (ok i).both (buildM ok is 0 (n-1)) Formula.and
  | i::is, t+1, n => (unitOp (decide (n ≤ t+1))).next fun stop =>
      if stop then unitOp .top else
        ((ok i).both (buildM ok is (t+1) (n-1)) Formula.and).both
          (buildM ok is t (n-1)) Formula.or

private def buildCost (c : ι → ℕ) : List ι → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | i::is, 0, n => c i + buildCost c is 0 (n-1) + 1
  | i::is, t+1, n => 1 + (if n ≤ t+1 then 1 else
      c i + buildCost c is (t+1) (n-1) + 1 + buildCost c is t (n-1) + 1) + 1

def budgetM (ok : ι → Meter (Formula α)) (is : List ι) (t : ℕ) :=
  (countM is).next (buildM ok is t)

def budgetCost (c : ι → ℕ) (is : List ι) (t : ℕ) :=
  is.length + 1 + buildCost c is t is.length + 1

@[simp] theorem budgetM_out (ok : ι → Meter (Formula α)) (is : List ι) (t : ℕ) :
    (budgetM ok is t).out = budget (fun i => (ok i).out) is t := by
  simp only [budgetM,Meter.next,count_spec,budget]
  induction is generalizing t with
  | nil => rfl
  | cons i is ih =>
    cases t <;> simp only [buildM,build,Meter.both,Meter.next,unitOp,List.length_cons,
      Nat.add_sub_cancel,decide_eq_true_eq,ih]
    split <;> rfl

theorem budgetM_steps (ok : ι → Meter (Formula α)) (is : List ι) (t : ℕ) :
    (budgetM ok is t).steps = budgetCost (fun i => (ok i).steps) is t := by
  simp only [budgetM,Meter.next,count_spec,budgetCost]
  suffices h : (buildM ok is t is.length).steps =
      buildCost (fun i => (ok i).steps) is t is.length by rw [h]
  induction is generalizing t with
  | nil => rfl
  | cons i is ih =>
    cases t <;> simp only [buildM,buildCost,Meter.both,Meter.next,unitOp,List.length_cons,
      Nat.add_sub_cancel,decide_eq_true_eq,ih]
    split <;> rfl

theorem budget_saturated (ok : ι → Formula α) (is : List ι) (t : ℕ) (h : is.length ≤ t) :
    budget ok is t = .top := by
  cases is <;> cases t <;> simp_all [budget,build]

theorem budgetCost_saturated (c : ι → ℕ) (i : ι) (is : List ι) (t : ℕ)
    (h : (i::is).length ≤ t) : budgetCost c (i::is) t = (i::is).length + 5 := by
  cases t <;> simp_all [budgetCost,buildCost]

#guard (budgetM (fun _ => unitOp (Formula.bot (α := Unit))) (List.range 30) 30).steps == 35
#guard (budgetM (fun _ => unitOp (Formula.bot (α := Unit))) (List.range 30) 29).steps == 267

assert_kernel_only budget_filter
assert_kernel_only budget_iff
assert_kernel_only budgetM_out
assert_kernel_only budgetM_steps
assert_kernel_only budget_saturated
assert_kernel_only budgetCost_saturated
end TetraStereo.Combinatorics.Universal.Noise
