import TetraStereo.Combinatorics.UniversalCellAlgebraicRankQuery
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Direct root ranks for the two inverse equations

The larger quadratic root can merge with the smaller. The positive
cubic root is simple, but the two roots below it can merge. In both
cases one rational equality determines the rank among distinct roots.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse
open Cell Polynomial

def levelCode (s p : ℚ) : RootCode := ([p,-2*s,3],if s^2 = 3*p then 0 else 1)
def gramCode (s p : ℚ) : RootCode := ([-p,0,s,2],if s^3 = 27*p then 1 else 2)

private theorem level_roots (s p : ℚ) (d : ℝ) (hp : 0 < (p:ℝ))
    (eq : 3*d^2-2*s*d+p = 0) (x : ℝ) :
    x ∈ realRoots [p,-2*s,3] ↔ x = d ∨ x = 2*(s:ℝ)/3-d := by
  let u := readCoeffs [p,-2*s,3]
  have eval (y : ℝ) : aeval y u = 3 * (y-d) * (y-(2*(s:ℝ)/3-d)) := by
    simp [u,readCoeffs]
    linarith only [eq]
  have nz : u ≠ 0 := by
    intro e
    have zero := congrArg (aeval (0:ℝ)) e
    simp [u,readCoeffs] at zero
    exact hp.ne' (by exact_mod_cast zero)
  rw [mem_realRoots,and_iff_right nz,eval]
  simp [mul_eq_zero,sub_eq_zero]

theorem levelCode_spec (s p : ℚ) {d : ℝ} (hp : 0 < (p:ℝ))
    (hi : (s:ℝ) ≤ 3*d) (eq : 3*d^2-2*s*d+p = 0) :
    Represents (levelCode s p) d := by
  have roots := level_roots s p d hp eq
  refine ⟨(roots d).mpr (.inl rfl),?_⟩
  change rootRank [p,-2*s,3] d = if s^2 = 3*p then 0 else 1
  unfold rootRank
  split
  next same =>
    have e : (s:ℝ)^2 = 3*(p:ℝ) := by exact_mod_cast same
    have t : 2*(s:ℝ)/3-d = d := by
      have z : (3*d-(s:ℝ))^2 = 0 := by linarith only [eq,e]
      linarith only [sq_eq_zero_iff.mp z]
    rw [Finset.card_eq_zero]
    ext x
    rw [Finset.mem_filter,roots,t]
    simp
    exact fun h => h.ge
  next diff =>
    have lt : 2*(s:ℝ)/3-d < d := by
      by_contra! le
      have e : (s:ℝ) = 3*d := by linarith only [le,hi]
      apply diff
      have z : (s:ℝ)^2 = 3*(p:ℝ) := by rw [e] at eq ⊢; linarith only [eq]
      exact_mod_cast z
    have f : ((realRoots [p,-2*s,3]).filter fun x => x < d) = {2*(s:ℝ)/3-d} := by
      ext x
      rw [Finset.mem_filter,roots,Finset.mem_singleton]
      constructor
      · rintro ⟨rfl|h,l⟩
        · exact (lt_irrefl _ l).elim
        exact h
      rintro rfl
      exact ⟨.inr rfl,lt⟩
    rw [f,Finset.card_singleton]

/-- Once T is divided out, the other roots solve the quadratic
2X²+(S+2T)X+T(S+2T) = 0. -/
private theorem gram_roots (s p : ℚ) {t u : ℝ} (ht : 0 < t)
    (cap : 6*t ≤ (s:ℝ)) (eq : t^2*s+2*t^3 = (p:ℝ))
    (dis : u^2 = ((s:ℝ)+2*t)*(s-6*t)) (x : ℝ) :
    x ∈ realRoots [-p,0,s,2] ↔
      x = t ∨ x = (-(s:ℝ)-2*t-u)/4 ∨ x = (-(s:ℝ)-2*t+u)/4 := by
  let poly := readCoeffs [-p,0,s,2]
  have eval : aeval x poly =
      2 * (x-t) * (x-(-(s:ℝ)-2*t-u)/4) * (x-(-(s:ℝ)-2*t+u)/4) := by
    simp [poly,readCoeffs]
    linear_combination eq + (x-t)/8 * dis
  have nz : poly ≠ 0 := by
    intro e
    have zero := congrArg (aeval (0:ℝ)) e
    simp [poly,readCoeffs] at zero
    have pos : 0 < (s:ℝ) := by linarith only [ht,cap]
    have hp : 0 < (p:ℝ) := eq ▸ (by positivity : 0 < t^2*(s:ℝ)+2*t^3)
    exact hp.ne' (by exact_mod_cast zero)
  rw [mem_realRoots,and_iff_right nz,eval]
  simp [mul_eq_zero,sub_eq_zero,or_assoc]

theorem gramCode_spec (s p : ℚ) {t : ℝ} (ht : 0 < t)
    (cap : 6*t ≤ (s:ℝ)) (eq : t^2*s+2*t^3 = (p:ℝ)) :
    Represents (gramCode s p) t := by
  have pos : 0 < (s:ℝ)+2*t := by linarith only [ht,cap]
  let u := Real.sqrt (((s:ℝ)+2*t)*(s-6*t))
  have un : 0 ≤ u := Real.sqrt_nonneg _
  have dis : u^2 = ((s:ℝ)+2*t)*(s-6*t) := Real.sq_sqrt
    (mul_nonneg pos.le (sub_nonneg.mpr cap))
  have small : u < (s:ℝ)+2*t := by
    apply (sq_lt_sq₀ un pos.le).mp
    linarith only [dis,mul_pos pos ht]
  let x := (-(s:ℝ)-2*t-u)/4
  let y := (-(s:ℝ)-2*t+u)/4
  have xl : x < t := by unfold x; linarith only [ht,pos,un]
  have yl : y < t := by unfold y; linarith only [ht,small]
  have roots := gram_roots s p ht cap eq dis
  refine ⟨(roots t).mpr (.inl rfl),?_⟩
  change rootRank [-p,0,s,2] t = if s^3 = 27*p then 1 else 2
  have f : ((realRoots [-p,0,s,2]).filter fun w => w < t) = {x,y} := by
    ext w
    rw [Finset.mem_filter,roots,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|r,l⟩
      · exact (lt_irrefl _ l).elim
      exact r
    rintro (rfl|rfl)
    · exact ⟨.inr (.inl rfl),xl⟩
    exact ⟨.inr (.inr rfl),yl⟩
  rw [rootRank,f]
  have identity : (s:ℝ)^3-27*(p:ℝ) = ((s:ℝ)-6*t)*(s+3*t)^2 := by
    linear_combination 27*eq
  split
  next same =>
    have e : (s:ℝ)^3 = 27*(p:ℝ) := by exact_mod_cast same
    have z := (mul_eq_zero.mp (identity.symm.trans (sub_eq_zero.mpr e))).resolve_right
      (pow_ne_zero 2 (show (s:ℝ)+3*t ≠ 0 by linarith only [ht,pos]))
    rw [z,mul_zero] at dis
    have xy : x = y := by unfold x y; rw [sq_eq_zero_iff.mp dis]; ring
    simp [xy]
  next diff =>
    have xy : x ≠ y := by
      intro e
      unfold x y at e
      have du : u = 0 := by linarith only [e]
      have z : (s:ℝ)-6*t = 0 :=
        (mul_eq_zero.mp (show ((s:ℝ)+2*t)*(s-6*t) = 0 by rw [← dis,du]; norm_num)).resolve_left
          pos.ne'
      have same : (s:ℝ)^3 = 27*(p:ℝ) :=
        sub_eq_zero.mp (by rw [identity,z,zero_mul])
      exact diff (by exact_mod_cast same)
    simp [xy]

assert_kernel_only levelCode_spec
assert_kernel_only gramCode_spec
end TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse
