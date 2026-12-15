import TetraStereo.Combinatorics.UniversalConst
import TetraStereo.Combinatorics.UniversalPolyDegree
import TetraStereo.Combinatorics.UniversalInfinity

/-!
# Symbolic signs at infinity, including degree drops

The nominal length of a coefficient list is an upper bound. The
leading coefficient may vanish only for some parameter assignments.
-/

namespace TetraStereo.Combinatorics.Universal

open Polynomial
variable {α : Type}

def UP.endAux : ℕ → UP α → Bool → Branch α ℤ
  | 0, _, _ => .leaf 0
  | k+1, p, right =>
    Branch.guardZero (lead p) (fun _ => endAux k p.dropLast right)
      (fun _ => (Branch.staticSign (lead p)).bind fun s =>
        .leaf (s * if right then 1 else (-1:ℤ)^(p.length-1)))

def UP.endSign (p : UP α) (right : Bool) := endAux p.length p right

theorem UP.read_endAux (ρ : α → ℝ) (k : ℕ) (p : UP α) (b : Bool) (h : p.length ≤ k) :
    (endAux k p b).read ρ = infinitySign (spec ρ p) b := by
  induction k generalizing p with
  | zero =>
    have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hp,endAux,infinitySign]
  | succ k ih =>
    rw [endAux,Branch.read_guardZero]
    split
    next hz =>
      rw [ih _ (by simp only [List.length_dropLast];omega),spec_dropLast ρ p hz]
    next hn =>
      rw [Branch.read_bind,Branch.read_staticSign,Branch.read_leaf,infinitySign,
        leadingCoeff_spec ρ p hn,natDegree_spec ρ p hn]

@[simp] theorem UP.read_endSign (ρ : α → ℝ) (p : UP α) (b : Bool) :
    (endSign p b).read ρ = infinitySign (spec ρ p) b :=
  read_endAux ρ _ p b le_rfl

def UP.zeroTest (p : UP α) := (endSign p true).choose fun s => if s = 0 then .top else .bot

theorem sign_eq_zero (x : ℝ) : sign x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [sign_neg h,h.ne]
  · simp [h]
  simp [sign_pos h,h.ne']

@[simp] theorem UP.holds_zeroTest (ρ : α → ℝ) (p : UP α) :
    (zeroTest p).Holds ρ ↔ spec ρ p = 0 := by
  simp only [zeroTest,Branch.holds_choose, read_endSign, infinitySign, if_true, mul_one,
    sign_eq_zero,leadingCoeff_eq_zero]
  split <;> simp_all

abbrev Conditions (α : Type) := List (UP α × ℤ)

def matchAt (ρ : α → ℝ) (ps : Conditions α) (x : ℝ) : Prop :=
  ∀ p ∈ ps, sign ((UP.spec ρ p.1).eval x) = p.2

def endMatch (ps : Conditions α) (b : Bool) : Formula α :=
  .all ps fun t => (UP.endSign t.1 b).choose fun s => if s = t.2 then .top else .bot

@[simp] theorem endMatch_iff (ρ : α → ℝ) (ps : Conditions α) (b : Bool) :
    (endMatch ps b).Holds ρ ↔ ∀ p ∈ ps, infinitySign (UP.spec ρ p.1) b = p.2 := by
  simp only [endMatch,Formula.holds_all,Branch.holds_choose,UP.read_endSign]
  exact forall_congr' fun t => forall_congr' fun _ => by split <;> simp_all

/-- Omit identically zero factors at the current parameter assignment. -/
def supportProduct : Conditions α → Branch α (UP α)
  | [] => .leaf [1]
  | (p,_) :: ps =>
    (supportProduct ps).bind fun f =>
      (UP.endSign p true).bind fun s => if s = 0 then .leaf f else .leaf (UP.times p f)

theorem support_spec (ρ : α → ℝ) (ps : Conditions α) :
    let f := UP.spec ρ ((supportProduct ps).read ρ)
    f ≠ 0 ∧ ∀ p ∈ ps, UP.spec ρ p.1 ≠ 0 → ∀ x, (UP.spec ρ p.1).eval x = 0 → f.eval x = 0 := by
  induction ps with
  | nil => simp [supportProduct]
  | cons a ps ih =>
    obtain ⟨p,i⟩ := a
    simp only [supportProduct,Branch.read_bind,UP.read_endSign,
      infinitySign,if_true,mul_one,sign_eq_zero,leadingCoeff_eq_zero]
    split
    next hz =>
      refine ⟨ih.1,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · intro h; exact (h hz).elim
      exact ih.2 _ ht
    next hn =>
      rw [Branch.read_leaf,UP.spec_times]
      refine ⟨mul_ne_zero hn ih.1,?_⟩
      intro t ht h x hx
      rw [eval_mul]
      rcases List.mem_cons.mp ht with rfl|ht
      · exact mul_eq_zero_of_left hx _
      exact mul_eq_zero_of_right _ (ih.2 t ht h x hx)

assert_kernel_only UP.read_endSign
assert_kernel_only UP.holds_zeroTest
assert_kernel_only support_spec

end TetraStereo.Combinatorics.Universal
