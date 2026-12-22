import TetraStereo.Gaussian.RealDegreeBounds
import TetraStereo.Gaussian.RealDegreeClassification

/-!
# Graviterra — admissible profiles with prescribed locations of the atoms

A location for atom i may be any real number at least one and at least i.
The second condition permits moving two consecutive atoms together,
while ensuring every evaluation is given by a finite sum.
-/

noncomputable section
namespace Graviterra.RealDegree
open Set ScalarIteration Finset

def Located (r : ℕ → ℝ) : Prop := ∀ i, 1 ≤ r i ∧ (i:ℝ) ≤ r i

def model (p : DegreeLaw) (r : ℕ → ℝ) (x : ℝ) := ∑' i, p.mass i * hinge x (r i)

variable {r : ℕ → ℝ} (hr : Located r) (p : DegreeLaw)
include hr

theorem Located.cutoff {x : ℝ} {n : ℕ} (le : x ≤ (n:ℝ)) :
    model p r x = ∑ i ∈ range n, p.mass i * hinge x (r i) := by
  apply tsum_eq_sum
  intro i hi
  have h : (n:ℝ) ≤ (i:ℝ) := Nat.cast_le.mpr (le_of_not_gt (mt mem_range.mpr hi))
  rw [hinge,max_eq_right (sub_nonpos.mpr (le.trans (h.trans (hr i).2))),mul_zero]

theorem Located.profile : Profile (model p r) := by
  constructor
  · refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    obtain ⟨n,hn⟩ := exists_nat_ge (max (a*x+b*y) (max x y))
    obtain ⟨z,u⟩ := max_le_iff.mp hn
    obtain ⟨ux,uy⟩ := max_le_iff.mp u
    rw [hr.cutoff p z,hr.cutoff p ux,hr.cutoff p uy,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    exact (mul_le_mul_of_nonneg_left (hinge_convex x y a b (r i) ha hb hab)
      (p.finite_nonneg i)).trans_eq (by ring)
  · intro x y h
    obtain ⟨n,hn⟩ := exists_nat_ge y
    rw [hr.cutoff p (h.trans hn),hr.cutoff p hn]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sub_nonneg.mp (difference h (r i)).1) (p.finite_nonneg i)
  · intro x y h
    obtain ⟨n,hn⟩ := exists_nat_ge y
    have m : ∑ i ∈ range n, p.mass i ≤ 1 :=
      (p.total.summable.sum_le_tsum (range n) (fun i _ => p.finite_nonneg i)).trans
        (p.total.tsum_eq.trans_le (sub_le_self _ p.infinity_nonneg))
    rw [hr.cutoff p hn,hr.cutoff p (h.trans hn),← sum_sub_distrib]
    refine le_trans ?_ (mul_le_of_le_one_left (sub_nonneg.mpr h) m)
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (difference h (r i)).2 (p.finite_nonneg i)
  intro x h
  have e (i : ℕ) : hinge x (r i) = 0 := max_eq_right (sub_nonpos.mpr (h.trans (hr i).1))
  simp [model,e]

omit hr

theorem standard : Located knot :=
  fun i => ⟨knot_one i,(lt_add_one (i:ℝ)).le⟩

def polygon (p : DegreeLaw) := model p knot

theorem polygon_chord (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    polygon p (knot k + t) = chord p k t := by
  have x : knot k + t ≤ knot (k+1) := by rw [knot_succ]; exact add_le_add le_rfl ht.2
  have z : knot k + t ≤ ((k+1+1:ℕ):ℝ) := by
    rw [Nat.cast_succ]
    exact x
  have a : ∑ i ∈ range (k+1), ((k:ℝ)-(i:ℝ))*p.mass i = p.transform k := by
    rw [sum_range_succ,sub_self,zero_mul,add_zero]
    rfl
  have zero : hinge (knot k+t) (knot (k+1)) = 0 := max_eq_right (sub_nonpos.mpr x)
  rw [polygon,standard.cutoff p z,sum_range_succ,zero,mul_zero,add_zero,chord,← a,DegreeLaw.cdf,mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have e : knot i ≤ knot k+t :=
    (knot_mono (Nat.le_of_lt_succ (mem_range.mp hi))).trans (le_add_of_nonneg_right ht.1)
  rw [hinge,max_eq_left (sub_nonneg.mpr e)]
  unfold knot
  ring

theorem polygon_fits : Fits p (polygon p) := by
  refine ⟨standard.profile p,?_⟩
  intro k
  simpa only [chord,add_zero,zero_mul] using
    polygon_chord p k (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)

#print axioms Located.cutoff
#print axioms Located.profile
#print axioms polygon_chord
#print axioms polygon_fits

end Graviterra.RealDegree
end
