import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Integer solutions of the graph margin equations

Opposite losses form unimodular pairs. Each genuine two-way interaction
takes more than half of both row budgets. Eliminating this matching
leaves integer linear combinations, even when the original losses are fractional.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

/-- The loss on the first vertex is a/b and that on the second is c/d. -/
def Cell (l k : ℝ) : Prop :=
  ∃ a b c d : ℕ, 0 < b ∧ 0 < d ∧ b*d = a*c+1 ∧ l*b = a ∧ k*d = c

theorem Cell.swap {l k : ℝ} (h : Cell l k) : Cell k l := by
  obtain ⟨a,b,c,d,hb,hd,he,hl,hk⟩ := h
  exact ⟨c,d,a,b,hd,hb,by rw [mul_comm, he, mul_comm a],hk,hl⟩

theorem Cell.nn {l k : ℝ} (h : Cell l k) : 0 ≤ l := by
  obtain ⟨a,b,c,d,hb,_,_,hl,_⟩ := h
  exact nonneg_of_mul_nonneg_left (by rw [hl]; positivity) (by exact_mod_cast hb)

theorem Cell.whole {l : ℝ} (h : Cell l 0) : ∃ n : ℕ, l = n := by
  obtain ⟨a,b,c,d,_,_,he,hl,hk⟩ := h
  have hc : c = 0 := by simpa using hk.symm
  have hb : b = 1 := (show b = 1 ∧ d = 1 by simpa [hc] using he).1
  exact ⟨a, by simpa [hb] using hl⟩

theorem Cell.half {l k : ℝ} (h : Cell l k) (hl : 0 < l) (hk : 0 < k) :
    1 ≤ 2*l*k := by
  obtain ⟨a,b,c,d,hb,hd,he,ea,ec⟩ := h
  have hbd : 0 < (b:ℝ)*d := by positivity
  have ha : 0 < (a:ℝ) := by rw [← ea]; positivity
  have hc : 0 < (c:ℝ) := by rw [← ec]; positivity
  have hac : 1 ≤ (a:ℝ)*c := by
    have u : 0 < a := by exact_mod_cast ha
    have v : 0 < c := by exact_mod_cast hc
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos u v).ne'
  have e : (b:ℝ)*d = a*(c:ℝ)+1 := by exact_mod_cast he
  apply le_of_mul_le_mul_right _ hbd
  calc
    _ = (a:ℝ)*c+1 := by rw [one_mul, e]
    _ ≤ 2*(a:ℝ)*c := by linarith
    _ = _ := by rw [← ea, ← ec]; ring

/-- The first row of the inverse has natural number entries. -/
theorem Cell.inverse {l k : ℝ} (h : Cell l k) :
    ∃ p q : ℕ, 0 < p ∧ ∀ x y : ℝ, x = p*(x-l*y) + q*(y-k*x) := by
  obtain ⟨a,b,c,d,hb,hd,he,ea,ec⟩ := h
  refine ⟨b*d,a*d,Nat.mul_pos hb hd,fun x y => ?_⟩
  have e : (b:ℝ)*d = a*(c:ℝ)+1 := by exact_mod_cast he
  push_cast
  linear_combination -x*e + (d:ℝ)*y*ea + (a:ℝ)*x*ec

variable {I : Type*} [Fintype I] {L : I → I → ℝ} {x : I → ℝ}

def step (L : I → I → ℝ) (x : I → ℝ) (i : I) := 1 + ∑ j, L i j * x j

def Mixed (L : I → I → ℝ) (i j : I) := 0 < L i j ∧ 0 < L j i

lemma step_mono (h : ∀ i j, Cell (L i j) (L j i)) : Monotone (step L) := by
  intro a b hab i
  exact add_le_add le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hab j) (h i j).nn)

lemma fixed_below (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x) (hs : step L x ≤ x) :
    ∃ y, 0 ≤ y ∧ y ≤ x ∧ step L y = y := by
  letI : Fact (0 ≤ x) := ⟨hx⟩
  let F : Set.Icc (0 : I → ℝ) x →o Set.Icc (0 : I → ℝ) x :=
    { toFun := fun z => ⟨step L z, fun i => add_nonneg zero_le_one
        (sum_nonneg fun j _ => mul_nonneg (h i j).nn (z.2.1 j)),
        (step_mono h z.2.2).trans hs⟩
      monotone' := fun _ _ hab => step_mono h hab }
  exact ⟨F.lfp, F.lfp.2.1, F.lfp.2.2, congrArg Subtype.val F.map_lfp⟩

lemma mixed_large (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x)
    (hs : step L x ≤ x) {i j : I} (hm : Mixed L i j) : x i < 2 * (L i j * x j) := by
  have hj := single_le_sum (s := univ) (f := fun k => L j k * x k)
    (fun k _ => mul_nonneg (h j k).nn (hx k)) (mem_univ i)
  have hj' : L j i * x i < x j := by linarith [show 1 + ∑ k, L j k * x k ≤ x j from hs j]
  have hhalf := (h i j).half hm.1 hm.2
  linarith [mul_le_mul_of_nonneg_right hhalf (hx i), mul_lt_mul_of_pos_left hj' hm.1]

/-- Two-way edges form a matching. -/
theorem matching (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x)
    (hs : step L x ≤ x) {i j k : I} (hj : Mixed L i j) (hk : Mixed L i k) : j = k := by
  classical
  by_contra bad
  have z := sum_le_sum_of_subset_of_nonneg (f := fun r => L i r * x r)
    (subset_univ ({j,k} : Finset I)) (fun r _ _ => mul_nonneg (h i r).nn (hx r))
  rw [sum_pair bad] at z
  linarith [mixed_large h hx hs hj, mixed_large h hx hs hk,
    show 1 + ∑ r, L i r * x r ≤ x i from hs i]

omit [Fintype I] in
private lemma round_outside (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x)
    {r : ℝ} (hr : r < 1) (hl : ∀ i, r * x i ≤ (⌊x i⌋₊:ℝ))
    (i : I) (s : Finset I) (hu : ∀ j ∈ s, ¬ Mixed L i j) :
    ∃ n : ℕ, r * (1 + ∑ j ∈ s, L i j * x j) < n ∧
      (n:ℝ) ≤ 1 + ∑ j ∈ s, L i j * x j := by
  have whole (j : I) (hj : j ∈ s) : ∃ m : ℕ, L i j = m := by
    rcases (h i j).nn.eq_or_lt with e|e
    · exact ⟨0, by simpa using e.symm⟩
    have z : L j i = 0 := le_antisymm (le_of_not_gt fun w => hu j hj ⟨e,w⟩) (h j i).nn
    exact Cell.whole (z ▸ h i j)
  choose! m hm using whole
  refine ⟨1 + ∑ j ∈ s, m j * ⌊x j⌋₊, ?_, ?_⟩
  · push_cast
    rw [mul_add, mul_one, mul_sum]
    apply add_lt_add_of_lt_of_le hr
    apply sum_le_sum
    intro j hj
    rw [hm j hj, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hl j) (by positivity)
  · push_cast
    apply add_le_add le_rfl
    apply sum_le_sum
    intro j hj
    rw [hm j hj]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (hx j)) (by positivity)

private lemma improve (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x)
    (hs : step L x = x) {r : ℝ} (hr : r < 1) (hl : ∀ i, r * x i ≤ (⌊x i⌋₊:ℝ))
    (i : I) : ∃ n : ℕ, r * x i < n ∧ (n:ℝ) ≤ x i := by
  classical
  have outer (u v : I) (hm : Mixed L u v) :
      ∃ n : ℕ, r * (x u - L u v * x v) < n ∧ (n:ℝ) ≤ x u - L u v * x v := by
    have z : x u - L u v * x v = 1 + ∑ j ∈ univ.erase v, L u j * x j := by
      have e := congrFun hs u
      unfold step at e
      rw [← add_sum_erase _ _ (mem_univ v)] at e
      linarith
    rw [z]
    exact round_outside h hx hr hl _ _ fun j hj hu =>
      (mem_erase.mp hj).1 (matching h hx hs.le hu hm)
  by_cases hm : ∃ j, Mixed L i j
  · obtain ⟨j,hj⟩ := hm
    obtain ⟨n,hn,bn⟩ := outer i j hj
    obtain ⟨m,hm,bm⟩ := outer j i ⟨hj.2,hj.1⟩
    obtain ⟨p,q,hp,eq⟩ := (h i j).inverse
    refine ⟨p*n+q*m, ?_, ?_⟩
    · push_cast
      calc
        _ = (p:ℝ)*(r*(x i-L i j*x j)) + (q:ℝ)*(r*(x j-L j i*x i)) := by
          linear_combination r * eq (x i) (x j)
        _ < _ := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hn (by positivity))
          (mul_le_mul_of_nonneg_left hm.le (by positivity))
    · push_cast
      exact (add_le_add (mul_le_mul_of_nonneg_left bn (Nat.cast_nonneg p))
        (mul_le_mul_of_nonneg_left bm (Nat.cast_nonneg q))).trans_eq (eq _ _).symm
  · have H := round_outside h hx hr hl i univ fun j _ hj => hm ⟨j,hj⟩
    change ∃ n : ℕ, r * step L x i < n ∧ (n:ℝ) ≤ step L x i at H
    rwa [hs] at H

/-- Every feasible real upper bound contains an exact integer fixed point. -/
theorem integral (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x) (hs : step L x ≤ x) :
    ∃ n : I → ℕ, (∀ i, (n i:ℝ) ≤ x i) ∧ step L (fun i => (n i:ℝ)) = fun i => (n i:ℝ) := by
  classical
  obtain ⟨y,hy,hyx,he⟩ := fixed_below h hx hs
  have hp (i : I) : 0 < y i := by
    have hi := congrFun he i
    rw [← hi]
    exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ => mul_nonneg (h i j).nn (hy j))
  refine ⟨fun i => ⌊y i⌋₊, fun i => (Nat.floor_le (hy i)).trans (hyx i), ?_⟩
  have eq : (fun i => (⌊y i⌋₊ : ℝ)) = y := by
    funext a
    apply le_antisymm (Nat.floor_le (hy a))
    by_contra! bad
    let f := fun i => (⌊y i⌋₊:ℝ) / y i
    obtain ⟨i,_,hi⟩ := exists_min_image univ f ⟨a,mem_univ _⟩
    have hr : f i < 1 := (hi a (mem_univ a)).trans_lt ((div_lt_one (hp a)).mpr bad)
    have hl (j) := (le_div_iff₀ (hp j)).mp (hi j (mem_univ j))
    obtain ⟨n,hn,bn⟩ := improve h hy he hr hl i
    have z : (n:ℝ) ≤ ⌊y i⌋₊ := by exact_mod_cast Nat.le_floor bn
    exact (hn.trans_le z).ne (div_mul_cancel₀ _ (hp i).ne')
  rw [eq, he]

#print axioms Cell.inverse
#print axioms matching
#print axioms integral
end Replication.GraphMargin
