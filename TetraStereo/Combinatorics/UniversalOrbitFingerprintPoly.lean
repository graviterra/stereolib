import TetraStereo.KernelOnly
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic

/-!
# Finite sampling separates unordered families of equal-length real rows

Read a row as a polynomial in t, first entry constant. A second
polynomial in s records the multiset of values of the row polynomials
at each t. A finite rectangular grid determines whether a given row
occurs. No distinctness of the rows or genericity of the samples is
needed.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint
open Polynomial
noncomputable section

def code : List ℝ → Polynomial ℝ
  | [] => 0
  | x :: xs => C x + X * code xs

theorem code_inj {xs ys : List ℝ} (h : xs.length = ys.length)
    (e : code xs = code ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using h.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have z := congrArg (eval 0) e
      simp [code] at z
      subst b
      rw [code,code,add_right_inj] at e
      exact congrArg (List.cons a) (ih (by simpa using h) (mul_left_cancel₀ X_ne_zero e))

theorem code_degree (xs : List ℝ) : (code xs).natDegree ≤ xs.length - 1 := by
  induction xs with
  | nil => simp [code]
  | cons a xs ih =>
    cases xs with
    | nil => simp [code]
    | cons b ys =>
      rw [code,natDegree_C_add]
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      simp only [List.length_cons] at ih ⊢
      omega

theorem grid_eq {f g : Polynomial ℝ} (n : ℕ) (hf : f.natDegree ≤ n)
    (hg : g.natDegree ≤ n)
    (h : ∀ t : ℕ, t ≤ n → f.eval (t : ℝ) = g.eval (t : ℝ)) : f = g := by
  apply eq_of_natDegree_lt_card_of_eval_eq f g (f := fun t : Fin (n+1) => (t.val:ℝ))
  · intro i j e
    exact Fin.ext (Nat.cast_injective e)
  · exact fun t => h t.val (Nat.le_of_lt_succ t.isLt)
  rw [Fintype.card_fin]
  exact Nat.lt_succ_of_le (max_le hf hg)

def probe (xs : List (List ℝ)) (s t : ℝ) : ℝ :=
  (xs.map fun row => s - (code row).eval t).prod

private def family (xs : List (List ℝ)) (t : ℝ) : Polynomial ℝ :=
  (xs.map fun row => X - C ((code row).eval t)).prod

private theorem eval_family (xs : List (List ℝ)) (s t : ℝ) :
    (family xs t).eval s = probe xs s t := by
  simp [family,probe,eval_list_prod,Function.comp_def]

private theorem family_degree (xs : List (List ℝ)) (t : ℝ) :
    (family xs t).natDegree ≤ xs.length := by
  induction xs with
  | nil => simp [family]
  | cons x xs ih =>
    rw [family,List.map_cons,List.prod_cons,List.length_cons]
    apply natDegree_mul_le.trans
    rw [natDegree_X_sub_C,add_comm]
    exact Nat.succ_le_succ ih

private def difference (ys : List (List ℝ)) (x : List ℝ) : Polynomial ℝ :=
  (ys.map fun y => code x - code y).prod

private theorem difference_degree {ys : List (List ℝ)} {x : List ℝ} {d : ℕ}
    (hy : ∀ y ∈ ys, y.length = d) (hx : x.length = d) :
    (difference ys x).natDegree ≤ ys.length * (d-1) := by
  induction ys with
  | nil => simp [difference]
  | cons y ys ih =>
    rw [List.forall_mem_cons] at hy
    rw [difference,List.map_cons,List.prod_cons,List.length_cons,Nat.succ_mul,add_comm]
    apply natDegree_mul_le.trans
    apply Nat.add_le_add _ (ih hy.2)
    apply (natDegree_sub_le _ _).trans
    exact max_le (hx ▸ code_degree x) (hy.1 ▸ code_degree y)

private theorem eval_difference (ys : List (List ℝ)) (x : List ℝ) (t : ℝ) :
    (difference ys x).eval t = probe ys ((code x).eval t) t := by
  simp [difference,probe,eval_list_prod,Function.comp_def]

theorem match_row {xs ys : List (List ℝ)} {d : ℕ}
    (hx : ∀ x ∈ xs, x.length = d) (hy : ∀ y ∈ ys, y.length = d)
    (hl : xs.length = ys.length)
    (h : ∀ s t : ℕ, s ≤ xs.length → t ≤ xs.length*(d-1) → probe xs s t = probe ys s t) :
    ∀ x ∈ xs, x ∈ ys := by
  intro x mem
  have zero : difference ys x = 0 := by
    apply grid_eq (xs.length*(d-1)) (by rw [hl]; exact difference_degree hy (hx x mem))
      (by simp)
    intro t ht
    have eq : family xs (t:ℝ) = family ys (t:ℝ) := by
      apply grid_eq xs.length (family_degree _ _) (by rw [hl]; exact family_degree _ _)
      intro s hs
      rw [eval_family,eval_family]
      exact h s t hs ht
    rw [eval_difference,← eval_family,← eq,eval_family,eval_zero,probe,List.prod_eq_zero_iff]
    exact List.mem_map.mpr ⟨x,mem,sub_self _⟩
  rw [difference,List.prod_eq_zero_iff,List.mem_map] at zero
  obtain ⟨y,mem',e⟩ := zero
  exact (code_inj ((hx x mem).trans (hy y mem').symm) (sub_eq_zero.mp e)).symm ▸ mem'

assert_kernel_only code_inj
assert_kernel_only code_degree
assert_kernel_only grid_eq
assert_kernel_only match_row
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint
