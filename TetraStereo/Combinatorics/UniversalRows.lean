import TetraStereo.Combinatorics.UniversalEnds

/-!
# Extract the joint sign conditions for one real coordinate

Only one scalar name is expanded at a time. Other variables remain
symbolic coefficients. Polarity pushes negations all the way to atoms.
-/
namespace TetraStereo.Combinatorics.Universal

open Polynomial
variable {α : Type}

def pairs (a b : List (Conditions α)) :=
  a.flatMap fun x => b.map fun y => x ++ y

def accepts (ρ : α → ℝ) (x : ℝ) (a : List (Conditions α)) : Prop :=
  ∃ ps ∈ a, matchAt ρ ps x

theorem accepts_pairs (ρ : α → ℝ) (x : ℝ) (a b : List (Conditions α)) :
    accepts ρ x (pairs a b) ↔ accepts ρ x a ∧ accepts ρ x b := by
  simp only [accepts,pairs,List.mem_flatMap,List.mem_map,matchAt]
  constructor
  · rintro ⟨_,⟨l,hl,r,hr,rfl⟩,h⟩
    simp only [List.forall_mem_append] at h
    exact ⟨⟨l,hl,h.1⟩,r,hr,h.2⟩
  · rintro ⟨⟨l,hl,ha⟩,r,hr,hb⟩
    exact ⟨_,⟨l,hl,r,hr,rfl⟩,List.forall_mem_append.mpr ⟨ha,hb⟩⟩

theorem accepts_append (ρ : α → ℝ) (x : ℝ) (a b : List (Conditions α)) :
    accepts ρ x (a ++ b) ↔ accepts ρ x a ∨ accepts ρ x b := by
  simp only [accepts,List.mem_append,or_and_right,exists_or]

variable [DecidableEq α] (i : α)

def expand : Expr α → UP α
  | .var j => if j = i then [0,1] else [.var j]
  | .rat q => [.rat q]
  | .add a b => UP.plus (expand a) (expand b)
  | .sub a b => UP.minus (expand a) (expand b)
  | .mul a b => UP.times (expand a) (expand b)

theorem eval_expand (ρ : α → ℝ) (x : ℝ) (e : Expr α) :
    (UP.spec ρ (expand i e)).eval x = e.eval (Function.update ρ i x) := by
  induction e with
  | var j => by_cases h : j = i <;> simp [expand,Function.update_apply,h]
  | rat => simp [expand]
  | add a b h k => simp [expand,UP.spec_plus,h,k]
  | sub a b h k => simp [expand,UP.spec_minus,h,k]
  | mul a b h k => simp [expand,UP.spec_times,h,k]

def atomRows (a b : Expr α) (ks : List ℤ) : List (Conditions α) :=
  ks.map fun k => [(expand i (.sub a b),k)]

theorem accepts_atom (ρ : α → ℝ) (x : ℝ) (a b : Expr α) (ks : List ℤ) :
    accepts ρ x (atomRows i a b ks) ↔
      sign (a.eval (Function.update ρ i x) - b.eval (Function.update ρ i x)) ∈ ks := by
  simp [accepts,atomRows,matchAt,eval_expand]

def rows : Formula α → Bool → List (Conditions α)
  | .top, b => if b then [[]] else []
  | .bot, b => if b then [] else [[]]
  | .lt a c, b => atomRows i a c (if b then [-1] else [0,1])
  | .le a c, b => atomRows i a c (if b then [-1,0] else [1])
  | .eq a c, b => atomRows i a c (if b then [0] else [-1,1])
  | .and a c, b =>
    if b then pairs (rows a b) (rows c b) else (rows a b) ++ (rows c b)
  | .or a c, b =>
    if b then (rows a b) ++ (rows c b) else pairs (rows a b) (rows c b)
  | .not a, b => rows a (!b)

theorem rows_iff (ρ : α → ℝ) (x : ℝ) (f : Formula α) (b : Bool) :
    accepts ρ x (rows i f b) ↔
      if b then f.Holds (Function.update ρ i x) else ¬ f.Holds (Function.update ρ i x) := by
  induction f generalizing b with
  | top | bot => cases b <;> simp [rows,accepts,matchAt]
  | lt a c | le a c | eq a c =>
    rcases lt_trichotomy (a.eval (Function.update ρ i x)) (c.eval (Function.update ρ i x))
      with h|h|h
    · cases b <;> simp [rows,accepts_atom,sign_neg (sub_neg.mpr h),h,h.le,h.ne]
    · cases b <;> simp [rows,accepts_atom,h]
    · cases b <;> simp [rows,accepts_atom,sign_pos (sub_pos.mpr h),h.not_gt,h.not_ge,h.ne']
  | and a c ha hc | or a c ha hc =>
    cases b <;> simp only [rows,Bool.false_eq_true,if_true,if_false,
      accepts_append,accepts_pairs,ha,hc,Formula.Holds]; tauto
  | not a ha => cases b <;> simp [rows,ha]

assert_kernel_only eval_expand
assert_kernel_only rows_iff
end TetraStereo.Combinatorics.Universal
