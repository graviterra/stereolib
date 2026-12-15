import TetraStereo.Combinatorics.UniversalHingeFiveSupport
import TetraStereo.Combinatorics.UniversalHingeFiveEdges

/-!
# Rigidity at the five-junction threshold

At equality every pair is pinned to its extreme. The two poles and
three rim sites are the sign classes of any affine dependence.
This conclusion concerns the junctions only. The individual bridge
atoms remain free to turn on circles.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Five
open Finset HexagonStrip
open scoped InnerProductSpace

private theorem saturated {t : ℝ} (x : Fin 5 → V)
    (bounds : ∀ i j, i ≠ j → 7*t ≤ ‖x i-x j‖^2 ∧ ‖x i-x j‖^2 ≤ 12*t)
    (w : Fin 5 → ℝ) (hz : ∑ i, w i = 0)
    (tight : 5*(∑ i, |w i|)^2 = 24*∑ i, w i^2)
    (h : Flip.form (fun i j => ‖x i-x j‖^2) w ≤ 0) (i j : Fin 5) (ij : i ≠ j)
    (nn : w i*w j ≠ 0) :
    ‖x i-x j‖^2 = if 0 < w i*w j then 12*t else 7*t := by
  let gap (i j : Fin 5) := 19*t*(w i*w j) + 5*t*(|w i| * |w j|) -
    (if i = j then 24*t*w i^2 else 0) - 2*(w i*w j*‖x i-x j‖^2)
  have g (i j : Fin 5) : 0 ≤ gap i j := by
    unfold gap
    by_cases e : i = j
    · rw [e,if_pos rfl,sub_self,norm_zero,← sq,← sq,sq_abs]
      exact le_of_eq (by ring)
    rw [if_neg e,← abs_mul]
    rcases le_total 0 (w i*w j) with a|a
    · rw [abs_of_nonneg a]
      linarith only [mul_le_mul_of_nonneg_left (bounds i j e).2 a]
    rw [abs_of_nonpos a]
    linarith only [mul_le_mul_of_nonpos_left (bounds i j e).1 a]
  have rows (i : Fin 5) : 0 ≤ ∑ j, gap i j := sum_nonneg (fun j _ => g i j)
  have eq : ∑ i, ∑ j, gap i j = 0 := by
    refine le_antisymm ?_ (sum_nonneg (fun i _ => rows i))
    simp only [gap,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,
      ← sum_mul,hz]
    unfold Flip.form at h
    linarith only [h,congrArg (fun z => t*z) tight]
  have row := (sum_eq_zero_iff_of_nonneg (fun i _ => rows i)).mp eq i (mem_univ _)
  have e := (sum_eq_zero_iff_of_nonneg (fun j _ => g i j)).mp row j (mem_univ _)
  unfold gap at e
  rw [if_neg ij,← abs_mul] at e
  apply mul_left_cancel₀ nn
  split
  · rename_i pos
    rw [abs_of_pos pos] at e
    linarith only [e]
  rename_i neg
  rw [abs_of_nonpos (le_of_not_gt neg)] at e
  linarith only [e]

theorem rigid {t : ℝ} (positive : 0 < t) (x : Fin 5 → V)
    (bounds : ∀ i j, i ≠ j → 7*t ≤ ‖x i-x j‖^2 ∧ ‖x i-x j‖^2 ≤ 12*t) :
    ∃ P : Finset (Fin 5), P.card = 2 ∧
      ∀ i j, i ≠ j → ‖x i-x j‖^2 = if i ∈ P ↔ j ∈ P then 12*t else 7*t := by
  have dep : ¬ AffineIndependent ℝ x := by
    intro h
    have g := h.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range x))) 1)
    norm_num [V,finrank_euclideanSpace] at g
  rw [← Flip.pd_sq_dist_iff,Flip.PD] at dep
  push Not at dep
  obtain ⟨w,hz,ne,h⟩ := dep
  have tight : 5*(∑ i, |w i|)^2 = 24*∑ i, w i^2 := by
    have a := balance w hz
    norm_num at a
    apply le_antisymm a
    apply le_of_mul_le_mul_left _ positive
    linarith only [energy_bound x bounds w hz,h]
  obtain ⟨P,c,s⟩ := tight_support w hz ne tight
  refine ⟨P,c,fun i j ij => ?_⟩
  rw [saturated x bounds w hz tight h i j ij (mul_ne_zero (s i j).2 (s j i).2)]
  simp only [(s i j).1]

theorem Fits.rigid {x : Fin 5 → V} {xs : List V} (h : Fits (20/57) x xs) :
    ∃ P : Finset (Fin 5), P.card = 2 ∧
      ∀ i j, i ≠ j → ‖x i-x j‖^2 = if i ∈ P ↔ j ∈ P then 192/57 else 112/57 := by
  have b (i j : Fin 5) (ne : i ≠ j) :
      8/3-2*(20/57) ≤ ‖x i-x j‖^2 ∧ ‖x i-x j‖^2 ≤ 8/3+2*(20/57) := by
    have ok := (fits_iff.mp h).1
    rcases ne.lt_or_gt with l|l
    · exact ok (x i,x j) (pairs_mem x i j l)
    rw [norm_sub_rev]
    exact ok (x j,x i) (pairs_mem x j i l)
  have br (i j : Fin 5) (ne : i ≠ j) :
      7*(16/57) ≤ ‖x i-x j‖^2 ∧ ‖x i-x j‖^2 ≤ 12*(16/57) := by
    constructor <;> linarith only [b i j ne]
  obtain ⟨P,c,f⟩ := Five.rigid (by norm_num) x br
  refine ⟨P,c,fun i j ne => ?_⟩
  rw [f i j ne]
  split <;> norm_num

/-- The short spans between classes have cosine 1/57. The long spans
within a class have cosine −13/19. The two-site class is unique. -/
theorem Fits.signature {x : Fin 5 → V} {xs : List V} (h : Fits (20/57) x xs) :
    ∃! P : Finset (Fin 5), P.card = 2 ∧
      (∀ i j, i ≠ j → ‖x i-x j‖^2 = if i ∈ P ↔ j ∈ P then 192/57 else 112/57) ∧
      List.Forall₂ (fun e m => ⟪x e.1-m,x e.2-m⟫_ℝ =
        if e.1 ∈ P ↔ e.2 ∈ P then -13/19 else 1/57) ten xs := by
  obtain ⟨P,c,f⟩ := h.rigid
  refine ⟨P,⟨c,f,?_⟩,?_⟩
  · rw [Fits,pairs,List.forall₂_map_left_iff] at h
    have all : List.Forall₂ (fun e m => e.1 < e.2 ∧ Bridge (x e.1) (x e.2) m (20/57))
        ten xs := by
      rw [List.forall₂_and_left]
      exact ⟨fun e he => (ten_iff ..).mp he,h⟩
    refine List.Forall₂.imp ?_ all
    rintro ⟨i,j⟩ m ⟨lt,ha,hb,_⟩
    have t := f i j (ne_of_lt lt)
    rw [← sub_sub_sub_cancel_right (x i) (x j) m,norm_sub_sq_real,ha,hb] at t
    change ⟪x i-m,x j-m⟫_ℝ = if i ∈ P ↔ j ∈ P then -13/19 else 1/57
    split <;> rename_i k <;> simp only [k,↓reduceIte] at t <;> linarith
  rintro Q ⟨d,g,_⟩
  have small : (P ∪ Q).card < (univ : Finset (Fin 5)).card :=
    (card_union_le P Q).trans_lt (by simp [c,d])
  obtain ⟨k,_,outside⟩ := exists_mem_notMem_of_card_lt_card small
  rw [mem_union,not_or] at outside
  ext i
  by_cases e : i = k
  · simp [e,outside]
  have eq := (g i k e).symm.trans (f i k e)
  constructor
  · intro v
    by_contra u
    norm_num [u,v,outside] at eq
  intro u
  by_contra v
  norm_num [u,v,outside] at eq

assert_kernel_only rigid
assert_kernel_only Fits.rigid
assert_kernel_only Fits.signature
end TetraStereo.Combinatorics.Universal.Hinge.Five
