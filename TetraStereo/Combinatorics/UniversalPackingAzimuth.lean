import TetraStereo.Combinatorics.UniversalPackingHemisphere
import Mathlib.Tactic.FinCases

/-!
# An open hemisphere with strictly obtuse projected directions

The same specified axis d must work for every vector and every pair.
The inequality compares dot products after projecting perpendicular to d,
with denominators cleared. Original angles may be acute.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

section
variable {I : Type} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v : I → E} {d : E}

private theorem opposite_coefficients (h : ∀ i, 0 < ⟪d,v i⟫_ℝ)
    {s : Finset I} {w : I → ℝ} (zero : ∑ j ∈ s, w j • v j = 0)
    {i : I} (hi : i ∈ s) (ne : w i ≠ 0) :
    (∃ j ∈ s, 0 < w j) ∧ (∃ j ∈ s, w j < 0) := by
  have e : ∑ j ∈ s, w j * ⟪d,v j⟫_ℝ = 0 := by
    have a := congrArg (fun u => ⟪d,u⟫_ℝ) zero
    simpa only [inner_sum,real_inner_smul_right,inner_zero_right] using a
  constructor
  · by_contra! bad
    have neg : ∑ j ∈ s, w j * ⟪d,v j⟫_ℝ < 0 :=
      Finset.sum_neg' (fun j hj => mul_nonpos_of_nonpos_of_nonneg (bad j hj) (h j).le)
        ⟨i,hi,mul_neg_of_neg_of_pos (lt_of_le_of_ne (bad i hi) ne) (h i)⟩
    exact (ne_of_lt neg) e
  by_contra! bad
  have pos : 0 < ∑ j ∈ s, w j * ⟪d,v j⟫_ℝ :=
    Finset.sum_pos' (fun j hj => mul_nonneg (bad j hj) (h j).le)
      ⟨i,hi,mul_pos (lt_of_le_of_ne (bad i hi) (Ne.symm ne)) (h i)⟩
  exact (ne_of_gt pos) e

private theorem separate_sums
    (k : ∀ i j, i ≠ j → ‖d‖^2 * ⟪v i,v j⟫_ℝ < ⟪d,v i⟫_ℝ * ⟪d,v j⟫_ℝ)
    (s : Finset I) (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (disjoint : ∀ i, p i * q i = 0) (pos : ∃ i ∈ s, 0 < p i) (neg : ∃ j ∈ s, 0 < q j) :
    ‖d‖^2 * ⟪∑ i ∈ s, p i • v i,∑ j ∈ s, q j • v j⟫_ℝ <
      ⟪d,∑ i ∈ s, p i • v i⟫_ℝ * ⟪d,∑ j ∈ s, q j • v j⟫_ℝ := by
  have less (i j : I) (g : 0 < p i * q j) :
      ‖d‖^2 * ⟪p i • v i,q j • v j⟫_ℝ < ⟪d,p i • v i⟫_ℝ * ⟪d,q j • v j⟫_ℝ := by
    have ne : i ≠ j := by rintro rfl; rw [disjoint] at g; exact lt_irrefl _ g
    simp only [real_inner_smul_left,real_inner_smul_right]
    convert mul_lt_mul_of_pos_left (k i j ne) g using 1 <;> ring
  have le (i j : I) :
      ‖d‖^2 * ⟪p i • v i,q j • v j⟫_ℝ ≤ ⟪d,p i • v i⟫_ℝ * ⟪d,q j • v j⟫_ℝ := by
    rcases (mul_nonneg (hp i) (hq j)).eq_or_lt with e|g
    · rcases mul_eq_zero.mp e.symm with z|z <;> simp [z]
    exact (less i j g).le
  obtain ⟨i,hi,pi⟩ := pos
  obtain ⟨j,hj,qj⟩ := neg
  rw [sum_inner]
  simp_rw [inner_sum,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum (fun b _ => le a b))
    ⟨i,hi,Finset.sum_lt_sum (fun b _ => le i b) ⟨j,hj,less i j (mul_pos pi qj)⟩⟩

theorem azimuth_independent (h : ∀ i, 0 < ⟪d,v i⟫_ℝ)
    (k : ∀ i j, i ≠ j → ‖d‖^2 * ⟪v i,v j⟫_ℝ < ⟪d,v i⟫_ℝ * ⟪d,v j⟫_ℝ) :
    LinearIndependent ℝ v := by
  apply linearIndependent_iff'.mpr
  intro s w zero i hi
  by_contra ne
  obtain ⟨⟨a,ha,pa⟩,⟨b,hb,qb⟩⟩ := opposite_coefficients h zero hi ne
  let p := fun j => max (w j) 0
  let q := fun j => max (-w j) 0
  have sep (j : I) : p j * q j = 0 ∧ p j - q j = w j := by
    rcases le_total 0 (w j) with pos | neg
    · simp [p,q,max_eq_left pos,max_eq_right (neg_nonpos.mpr pos)]
    simp [p,q,max_eq_right neg,max_eq_left (neg_nonneg.mpr neg)]
  have eq : ∑ j ∈ s, p j • v j = ∑ j ∈ s, q j • v j := by
    rw [← sub_eq_zero,← Finset.sum_sub_distrib]
    simp only [← sub_smul,fun j => (sep j).2]
    exact zero
  have f := separate_sums k s p q (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
    (fun j => (sep j).1) ⟨a,ha,pa.trans_le (le_max_left _ _)⟩
    ⟨b,hb,(neg_pos.mpr qb).trans_le (le_max_left _ _)⟩
  rw [eq,real_inner_self_eq_norm_sq,← sq,← mul_pow] at f
  have g := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm d (∑ j ∈ s, q j • v j)) 2
  rw [sq_abs] at g
  exact (not_lt_of_ge g) f

end

theorem azimuth {I : Type} {v : I → V} {d : V}
    (h : ∀ i, 0 < ⟪d,v i⟫_ℝ)
    (k : ∀ i j, i ≠ j → ‖d‖^2 * ⟪v i,v j⟫_ℝ < ⟪d,v i⟫_ℝ * ⟪d,v j⟫_ℝ) :
    LinearIndependent ℝ v :=
  azimuth_independent h k

theorem azimuth_card {I : Type} [Fintype I] {v : I → V} {d : V}
    (h : ∀ i, 0 < ⟪d,v i⟫_ℝ)
    (k : ∀ i j, i ≠ j → ‖d‖^2 * ⟪v i,v j⟫_ℝ < ⟪d,v i⟫_ℝ * ⟪d,v j⟫_ℝ) :
    Fintype.card I ≤ 3 := by
  simpa [V,finrank_euclideanSpace] using (azimuth h k).fintype_card_le_finrank

/-- A common axis for the three cyclic permutations of (m+1,m,m). -/
def acuteAxis : V := !₂[1,1,1]

def acuteTriple (m : ℝ) : Fin 3 → V :=
  ![!₂[m+1,m,m],!₂[m,m+1,m],!₂[m,m,m+1]]

theorem acute_readings (m : ℝ) (i : Fin 3) :
    ⟪acuteAxis,acuteTriple m i⟫_ℝ = 3*m+1 ∧ ‖acuteTriple m i‖^2 = 3*m^2+2*m+1 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply]
  fin_cases i <;> constructor <;> simp [acuteTriple,acuteAxis,Fin.sum_univ_succ]
    <;> ring

theorem acute_pair (m : ℝ) {i j : Fin 3} (ne : i ≠ j) :
    ⟪acuteTriple m i,acuteTriple m j⟫_ℝ = 3*m^2+2*m := by
  fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim
    | simp [acuteTriple,PiLp.inner_apply,Fin.sum_univ_succ]; ring

/-- All three pairwise dot products are positive. The shared axis still
certifies independence, with a gap of exactly one in every cleared inequality. -/
theorem acute_example (m : ℝ) (hm : 0 < m) :
    (∀ i, 0 < ⟪acuteAxis,acuteTriple m i⟫_ℝ) ∧
    (∀ i j, i ≠ j → 0 < ⟪acuteTriple m i,acuteTriple m j⟫_ℝ ∧
      ‖acuteAxis‖^2 * ⟪acuteTriple m i,acuteTriple m j⟫_ℝ + 1 =
        ⟪acuteAxis,acuteTriple m i⟫_ℝ * ⟪acuteAxis,acuteTriple m j⟫_ℝ) ∧
    LinearIndependent ℝ (acuteTriple m) := by
  have na : ‖acuteAxis‖^2 = 3 := by
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    norm_num [acuteAxis,Fin.sum_univ_succ]
  have pos (i : Fin 3) : 0 < ⟪acuteAxis,acuteTriple m i⟫_ℝ := by
    rw [(acute_readings m i).1]
    positivity
  have gap (i j : Fin 3) (ne : i ≠ j) :
      ‖acuteAxis‖^2 * ⟪acuteTriple m i,acuteTriple m j⟫_ℝ + 1 =
        ⟪acuteAxis,acuteTriple m i⟫_ℝ * ⟪acuteAxis,acuteTriple m j⟫_ℝ := by
    rw [na,acute_pair m ne,(acute_readings m i).1,(acute_readings m j).1]
    ring
  refine ⟨pos,fun i j ne => ⟨?_,gap i j ne⟩,azimuth pos ?_⟩
  · rw [acute_pair m ne]
    positivity
  intro i j ne
  rw [← gap i j ne]
  exact lt_add_one _

assert_kernel_only acute_readings
assert_kernel_only acute_pair
assert_kernel_only acute_example
assert_kernel_only azimuth_independent
assert_kernel_only azimuth
assert_kernel_only azimuth_card

end
end TetraStereo.Combinatorics.Universal.Packing
