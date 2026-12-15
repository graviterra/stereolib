import TetraStereo.Combinatorics.UniversalHingeFive
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A common balanced direction for two triples of junctions

The six lifted vectors (pᵢ,1,0), (−qⱼ,0,1) in dimension five give a
dependence balancing each side separately. The common vector may vanish
in a degenerate configuration. Centering the squared cross-distances gives
a bound on its squared norm using only the width of the interval.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open Finset HexagonStrip

theorem crossing_weights (p q : Fin 3 → V) :
    ∃ a b : Fin 3 → ℝ, (∑ i, a i = 0) ∧ (∑ j, b j = 0) ∧
      (∑ i, a i • p i = ∑ j, b j • q j) ∧
      ((0 < ∑ i, |a i|) ∨ (0 < ∑ j, |b j|)) := by
  let lift : Fin 3 ⊕ Fin 3 → V × ℝ × ℝ :=
    Sum.elim (fun i => (p i,1,0)) (fun j => (-q j,0,1))
  have dep : ¬ LinearIndependent ℝ lift := by
    intro h
    have g := h.fintype_card_le_finrank
    norm_num [Module.finrank_prod,V,finrank_euclideanSpace] at g
  obtain ⟨w,hw,k,hk⟩ := Fintype.not_linearIndependent_iff.mp dep
  rw [Fintype.sum_sum_type] at hw
  refine ⟨fun i => w (.inl i),fun j => w (.inr j),?_,?_,?_,?_⟩
  · simpa [lift,Prod.snd_sum,Prod.fst_sum] using congrArg (fun x => x.2.1) hw
  · simpa [lift,Prod.snd_sum] using congrArg (fun x => x.2.2) hw
  · have g := congrArg Prod.fst hw
    simpa [lift,Prod.fst_sum,smul_neg,← sub_eq_add_neg,sub_eq_zero] using g
  cases k with
  | inl i =>
    exact Or.inl (sum_pos' (fun j _ => abs_nonneg _) ⟨i,mem_univ _,abs_pos.mpr hk⟩)
  | inr j =>
    exact Or.inr (sum_pos' (fun i _ => abs_nonneg _) ⟨j,mem_univ _,abs_pos.mpr hk⟩)

private theorem centered_product {l u d : ℝ} (t : ℝ) (h : d ∈ Set.Icc l u) :
    -2 * (t*d) ≤ -(u+l)*t + (u-l)*|t| := by
  rcases le_total 0 t with pos|neg
  · rw [abs_of_nonneg pos]
    linarith only [mul_le_mul_of_nonneg_left h.1 pos]
  rw [abs_of_nonpos neg]
  linarith only [mul_le_mul_of_nonpos_left h.2 neg]

theorem mixed_energy (p q : Fin 3 → V) (l u : ℝ)
    (bounds : ∀ i j, ‖p i-q j‖^2 ∈ Set.Icc l u)
    (a b : Fin 3 → ℝ) (ha : ∑ i, a i = 0) (hb : ∑ j, b j = 0)
    (same : ∑ i, a i • p i = ∑ j, b j • q j) :
    4*‖∑ i, a i • p i‖^2 ≤ (u-l) * (∑ i, |a i|) * (∑ j, |b j|) := by
  have pair (i j : Fin 3) :
      -2 * (a i * b j * ‖p i-q j‖^2) ≤
        -(u+l)*(a i*b j) + (u-l)*(|a i| * |b j|) := by
    rw [← abs_mul]
    exact centered_product _ (bounds i j)
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => pair i j))
  simp only [sum_add_distrib,← mul_sum,← sum_mul,hb,mul_zero,zero_add] at h
  have e := inner_sum_smul_sum_smul_of_sum_eq_zero p ha q hb
  rw [← same,real_inner_self_eq_norm_sq] at e
  simp only [← sq] at e
  linarith only [e,h]

assert_kernel_only crossing_weights
assert_kernel_only mixed_energy
end TetraStereo.Combinatorics.Universal.Hinge
