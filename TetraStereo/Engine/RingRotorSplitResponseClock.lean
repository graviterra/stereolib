import TetraStereo.Engine.RingRotorSplitResponseTransfer
import TetraStereo.Engine.RingRotorSplitSwitchPlateau
import TetraStereo.Engine.RingRotorSplitExitInfo

/-!
# Prefix sums for arbitrary cumulative log clocks and finite or infinite futures
-/
set_option autoImplicit false
noncomputable section
open Filter Real Set Topology
namespace TetraStereo.Engine.RingSaddle.Response.Clock
open Bridge.Scale
variable {a t : ℝ} {S : ℕ → ℝ} {k m : ℕ} {N : Option ℕ}

def row (S : ℕ → ℝ) (i : ℕ) : ℝ × ℝ := (exp (S (i+1) - S i),1)
def rows (S : ℕ → ℝ) (k : ℕ) : Word := (List.range k).map (row S)
def read (a : ℝ) (S : ℕ → ℝ) : Option ℕ → ℝ → ℝ
  | some m => prefixValue a (row S) m
  | none => total a (row S)

theorem read_shape (a) (S) (N) : Shape (read a S N) := by
  cases N with
  | none => exact total_shape _ (fun _ => zero_le_one) one_pos
  | some m => exact prefix_shape _ (fun _ => zero_le_one) m

def Covers (k : ℕ) : Option ℕ → Prop
  | some n => k ≤ n
  | none => True

theorem bounds (ha : 0 ≤ a) (ht : 0 < t) (hn : Covers k N) :
    W a (rows S k) / (1 + Q (rows S k) * W a (rows S k) / t) ≤ read a S N t ∧
    (0 < Q (rows S k) → read a S N t ≤ W a (rows S k) + t / Q (rows S k)) := by
  have hpre {n} (h : k ≤ n) : rows S k <+: rows S n := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨(List.range i).map (row S ∘ fun x => k+x), by simp [rows,List.range_add]⟩
  have hg (i) : 0 < (row S i).1 ∧ 0 ≤ (row S i).2 := ⟨exp_pos _,zero_le_one⟩
  cases N with
  | some n =>
    apply at_prefix ha ht _ (hpre hn)
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact hg i
  | none =>
    exact total_bounds ha ht hg (prefix_bounded a (fun i => (hg i).2) one_pos one_pos)
      ((eventually_ge_atTop k).mono fun _ h => hpre h)

private theorem app (a : ℝ) (u : Word) (p : ℝ × ℝ) :
    W a (u ++ [p]) = W a u + P u * (p.1+a)^2 ∧
    Q (u ++ [p]) = Q u + p.2 / p.1^2 / P u := by
  induction u with
  | nil => simp [W,Q,P]
  | cons q u ih =>
    obtain ⟨r,e⟩ := q
    simp only [List.cons_append,W,Q,ih.1,ih.2,P,List.map_cons,List.prod_cons,mul_pow]
    constructor
    · ring
    · rw [← add_assoc,add_div,div_div, mul_comm (r^2)]

theorem sums (hS : S 0 = 0) (a : ℝ) (k : ℕ) :
    W a (rows S k) = ∑ i ∈ Finset.range k, (exp (S (i+1)) + a * exp (S i))^2 ∧
    Q (rows S k) = ∑ i ∈ Finset.range k, exp (-(2*S (i+1))) := by
  have prod (j : ℕ) : ((rows S j).map Prod.fst).prod = exp (S j) := by
    induction j with
    | zero => simp [rows,hS]
    | succ j ih =>
      rw [rows,List.range_succ,List.map_append,List.map_append,List.prod_append]
      rw [rows] at ih
      rw [ih]
      simp [row,exp_sub]
      field_simp
  induction k with
  | zero => simp [rows,W,Q]
  | succ k ih =>
    have hh : rows S (k+1) = rows S k ++ [row S k] := by simp [rows,List.range_succ]
    obtain ⟨h₁,h₂⟩ := app a (rows S k) (row S k)
    rw [hh,h₁,h₂,ih.1,ih.2,Finset.sum_range_succ,Finset.sum_range_succ,P,prod]
    simp only [row,exp_sub,exp_neg,two_mul,exp_add]
    have he := exp_pos (S k)
    have he' := exp_pos (S (k+1))
    constructor <;> field_simp

theorem positive (ha : 0 ≤ a) (hS : S 0 = 0) (hn : Covers 1 N) (ht : 0 < t) :
    0 < read a S N t := by
  refine lt_of_lt_of_le ?_ (bounds (S := S) ha ht hn).1
  rw [(sums hS a 1).1,(sums hS a 1).2]
  simp only [Finset.sum_range_one]
  positivity

theorem as_record (a s : ℝ) (x : ℕ → ℝ) (N : Option ℕ) :
    read a (SplitExit.walk x) N (exp (2*s)) = SplitExit.record a s x N := by
  have e (n : ℕ) : prefixValue a (row (SplitExit.walk x)) n (exp (2*s)) =
      SplitExit.finiteJ a s x n := by
    unfold prefixValue value SplitExit.finiteJ SplitExit.word
    rw [List.map_map,List.map_map]
    generalize List.range n = l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,Function.comp_apply,row,SplitExit.walk_step,add_sub_cancel_left,
        one_div,← exp_neg,Bridge.precision,Bridge.info] at ih ⊢
      rw [ih]
  cases N with
  | some n => exact e n
  | none => exact iSup_congr e

assert_kernel_only sums
assert_kernel_only bounds
assert_kernel_only as_record
end TetraStereo.Engine.RingSaddle.Response.Clock
