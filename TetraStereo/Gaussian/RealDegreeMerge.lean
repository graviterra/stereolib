import TetraStereo.Gaussian.RealDegreeModels

/-!
# Graviterra — merging a pair of adjacent masses

Place both masses a and b at their common barycentre m + b/(a+b).
All integer values survive this move. The cost is calculated before any
division by a positive mass, so the formula includes the empty pair.
-/

noncomputable section
namespace Graviterra.RealDegree
open ScalarIteration Finset

variable (p : DegreeLaw) (k : ℕ)

def share (p : DegreeLaw) (k : ℕ) := p.mass (k+1) / (p.mass k + p.mass (k+1))

theorem share_unit : share p k ∈ Set.Icc (0:ℝ) 1 := by
  have a := p.finite_nonneg k
  have b := p.finite_nonneg (k+1)
  refine ⟨div_nonneg b (add_nonneg a b),?_⟩
  rcases (add_nonneg a b).eq_or_lt with e|e
  · rw [share,← e,div_zero]
    exact zero_le_one
  exact (div_le_one e).mpr (le_add_of_nonneg_left a)

theorem share_mass :
    (p.mass k + p.mass (k+1)) * share p k = p.mass (k+1) := by
  by_cases e : p.mass k + p.mass (k+1) = 0
  · rw [e,zero_mul]
    linarith only [e,p.finite_nonneg k,p.finite_nonneg (k+1)]
  exact mul_div_cancel₀ _ e

def move (p : DegreeLaw) (k i : ℕ) :=
  if i = k ∨ i = k+1 then knot k + share p k else knot i

theorem located_move : Located (move p k) := by
  intro i
  unfold move
  split
  · next e =>
    have g := le_add_of_nonneg_right (a := knot k) (share_unit p k).1
    refine ⟨(knot_one k).trans g,le_trans ?_ g⟩
    rcases e with rfl|rfl
    · exact (lt_add_one _).le
    rw [Nat.cast_succ]
    exact le_rfl
  exact standard i

def merged (p : DegreeLaw) (k : ℕ) := model p (move p k)

theorem merge_difference (x : ℝ) :
    merged p k x = polygon p x +
      p.mass k * (hinge x (knot k + share p k) - hinge x (knot k)) +
      p.mass (k+1) * (hinge x (knot k + share p k) - hinge x (knot (k+1))) := by
  let a := p.mass k * (hinge x (knot k + share p k) - hinge x (knot k))
  let b := p.mass (k+1) * (hinge x (knot k + share p k) - hinge x (knot (k+1)))
  have point (i : ℕ) :
      p.mass i * hinge x (move p k i) = p.mass i * hinge x (knot i) +
        (if i = k then a else 0) + (if i = k+1 then b else 0) := by
    by_cases u : i = k
    · subst i
      simp [move,a]
      ring
    by_cases v : i = k+1
    · subst i
      simp [move,b]
      ring
    simp [move,u,v]
  obtain ⟨m,hm⟩ := exists_nat_ge x
  let n := m+(k+1)+1
  have le : x ≤ (n:ℝ) := hm.trans (Nat.cast_le.mpr (by unfold n; omega))
  have u : k ∈ range n := mem_range.mpr (by unfold n; omega)
  have v : k+1 ∈ range n := mem_range.mpr (by unfold n; omega)
  rw [merged,polygon,(located_move p k).cutoff p le,standard.cutoff p le]
  simp only [point,sum_add_distrib,sum_ite_eq',if_pos u,if_pos v]
  rfl

theorem merge_formula (x : ℝ) :
    merged p k x = polygon p x +
      max ((p.mass k + p.mass (k+1)) * (x-knot k) - p.mass (k+1)) 0 -
      p.mass k * hinge x (knot k) - p.mass (k+1) * hinge x (knot k+1) := by
  have e : (p.mass k + p.mass (k+1)) * hinge x (knot k + share p k) =
      max ((p.mass k + p.mass (k+1)) * (x-knot k) - p.mass (k+1)) 0 := by
    rw [hinge,mul_max_of_nonneg _ _ (add_nonneg (p.finite_nonneg k) (p.finite_nonneg (k+1))),
      mul_zero,← sub_sub,mul_sub,share_mass]
  rw [merge_difference,knot_succ,← e]
  ring

theorem same_integer (i : ℕ) : merged p k (knot i) = p.transform i := by
  rw [merge_formula,(polygon_fits p).sample]
  have w := add_nonneg (p.finite_nonneg k) (p.finite_nonneg (k+1))
  rcases le_or_gt i k with ik|ik
  · have h := knot_mono ik
    have e : (p.mass k + p.mass (k+1)) * (knot i - knot k) - p.mass (k+1) ≤ 0 :=
      sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos w (sub_nonpos.mpr h)).trans
        (p.finite_nonneg _))
    simp only [max_eq_right e,hinge,max_eq_right (sub_nonpos.mpr h),
      max_eq_right (sub_nonpos.mpr (h.trans (lt_add_one _).le)),mul_zero,sub_zero,add_zero]
  have h : knot k + 1 ≤ knot i := (knot_succ k).symm.trans_le (knot_mono ik)
  have e : 0 ≤ (p.mass k + p.mass (k+1)) * (knot i - knot k) - p.mass (k+1) := by
    have a : 1 ≤ knot i - knot k := by linarith only [h]
    linarith only [p.finite_nonneg k,mul_le_mul_of_nonneg_left a w]
  rw [max_eq_left e,hinge,hinge,max_eq_left (sub_nonneg.mpr h),
    max_eq_left (sub_nonneg.mpr ((lt_add_one _).le.trans h))]
  ring

theorem merged_fits : Fits p (merged p k) :=
  ⟨(located_move p k).profile p,same_integer p k⟩

#print axioms share_unit
#print axioms share_mass
#print axioms merge_formula
#print axioms same_integer
#print axioms merged_fits

end Graviterra.RealDegree
end
