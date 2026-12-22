import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Star.Module
import Mathlib.Data.Real.Star
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Meet ranks and sequential scores

The trace can be the real part of a complex trace. We use only cyclicity, normalization
and positivity on squares. Finite upper cuts are operators. For unbounded observables
the convergence of binned scalar moments is an explicit hypothesis.
-/

noncomputable section
open Filter
open scoped Topology

namespace GaussianNoise.Sequential

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

structure Trace (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A] where
  τ : A →ₗ[ℝ] ℝ
  unit : τ 1 = 1
  cyc : ∀ x y, τ (x * y) = τ (y * x)
  pos : ∀ x, 0 ≤ τ (star x * x)

structure Projection (p : A) : Prop where
  adj : star p = p
  idem : p * p = p

variable (T : Trace A)

theorem luders {p : A} (hp : Projection p) (q : A) :
    T.τ (p * q * p) = T.τ (p * q) := by
  rw [T.cyc (p * q), ← mul_assoc, hp.idem]

/-- The excess is a square for *any* common subprojection, hence also for the meet. -/
theorem projection_gap {p q e : A} (hp : Projection p) (hq : Projection q)
    (he : Projection e) (pe : p * e = e) (qe : q * e = e) :
    T.τ (p * q) - T.τ e = T.τ (star (q * p - e) * (q * p - e)) := by
  have ep : e * p = e := by simpa [he.adj, hp.adj] using congrArg star pe
  have eq : e * q = e := by simpa [he.adj, hq.adj] using congrArg star qe
  rw [star_sub, star_mul, hp.adj, hq.adj, he.adj, sub_mul, mul_sub, mul_sub,
      ← mul_assoc (p * q) q p, mul_assoc p q q, hq.idem, mul_assoc p q e,
      qe, pe, ← mul_assoc e q p, eq, ep, he.idem, sub_self, sub_zero, map_sub, luders T hp]

theorem dominates_meet {p q e : A} (hp : Projection p) (hq : Projection q)
    (he : Projection e) (pe : p * e = e) (qe : q * e = e) :
    T.τ e ≤ T.τ (p * q) :=
  sub_nonneg.mp ((projection_gap T hp hq he pe qe).symm ▸ T.pos (q * p - e))

/-- Two binned scores. The offset may be negative. Positive increments multiply
upper projections. The dominance proof does not even need nesting. -/
structure Cuts (A : Type*) [Ring A] [StarRing A] where
  n : ℕ
  m : ℕ
  u : ℝ
  v : ℝ
  a : Fin n → ℝ
  b : Fin m → ℝ
  p : Fin n → A
  q : Fin m → A
  meet : Fin n → Fin m → A
  ha : ∀ i, 0 ≤ a i
  hb : ∀ j, 0 ≤ b j
  hp : ∀ i, Projection (p i)
  hq : ∀ j, Projection (q j)
  he : ∀ i j, Projection (meet i j)
  pe : ∀ i j, p i * meet i j = meet i j
  qe : ∀ i j, q j * meet i j = meet i j

def Cuts.left (c : Cuts A) : A := c.u • (1 : A) + ∑ i, c.a i • c.p i

def Cuts.right (c : Cuts A) : A := c.v • (1 : A) + ∑ j, c.b j • c.q j

theorem left_adjoint [StarModule ℝ A] (c : Cuts A) : star c.left = c.left := by
  simp [Cuts.left, star_sum, fun i => (c.hp i).adj]

theorem right_adjoint [StarModule ℝ A] (c : Cuts A) : star c.right = c.right := by
  simp [Cuts.right, star_sum, fun j => (c.hq j).adj]

def productMoment (c : Cuts A) (pair : Fin c.n → Fin c.m → ℝ) : ℝ :=
  c.u * c.v + (∑ j, c.u * (c.b j * T.τ (c.q j))) +
    (∑ i, c.a i * (c.v * T.τ (c.p i))) +
    ∑ i, ∑ j, c.a i * (c.b j * pair i j)

theorem binned_trace (c : Cuts A) :
    T.τ (c.left * c.right) = productMoment T c (fun i j => T.τ (c.p i * c.q j)) := by
  rw [Cuts.left, Cuts.right, add_mul, mul_add, mul_add]
  simp only [productMoment, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    map_add, map_sum, map_smul, smul_eq_mul, T.unit]
  rw [Finset.sum_comm]
  simp only [mul_comm, mul_left_comm, add_assoc]

def rankMoment (c : Cuts A) : ℝ := productMoment T c (fun i j => T.τ (c.meet i j))

theorem binned_dominance (c : Cuts A) :
    rankMoment T c ≤ T.τ (c.left * c.right) := by
  rw [binned_trace]
  apply add_le_add_right
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (dominates_meet T (c.hp i) (c.hq j) (c.he i j) (c.pe i j) (c.qe i j)) (c.hb j)) (c.ha i)

theorem limit_dominance (c : ℕ → Cuts A) {r x : ℝ}
    (hr : Tendsto (fun n => rankMoment T (c n)) atTop (𝓝 r))
    (hx : Tendsto (fun n => T.τ ((c n).left * (c n).right)) atTop (𝓝 x)) :
    r ≤ x :=
  le_of_tendsto_of_tendsto' hr hx (fun n => binned_dominance T (c n))

/-- Positivity of the square of the sum minus t times the common score. -/
theorem gram [StarModule ℝ A] {x y w z : A}
    (hx : star x = x) (hy : star y = y) (hw : star w = w) (hz : star z = z) (t : ℝ) :
    2 * t * (T.τ (x * z) + T.τ (y * z) + T.τ (w * z)) ≤
      T.τ (x * x) + T.τ (y * y) + T.τ (w * w) + t ^ 2 * T.τ (z * z) +
      2 * (T.τ (x * y) + T.τ (x * w) + T.τ (y * w)) := by
  have h := T.pos (x + y + w - t • z)
  simp only [star_sub, star_add, star_smul, star_trivial, hx, hy, hw, hz, add_mul,
    mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, map_sub, map_add,
    map_smul, smul_eq_mul] at h
  rw [T.cyc y x, T.cyc w x, T.cyc w y, T.cyc z x, T.cyc z y, T.cyc z w] at h
  linarith only [h]

/-- Variances and score products enter only through sums, so pooled bounds suffice.
Here d bounds the average coin variance, v the reference variance and m the average
coin-reference rank moment. The parameter t is chosen by the experimenter. -/
def floorAt (t m d v : ℝ) := (6 * t * m - 3 * d - t ^ 2 * v) / 6

theorem pooled_bound {a b c t m d v D V M : ℝ} (ht : 0 ≤ t)
    (hgram : 2 * t * M ≤ D + t ^ 2 * V + 2 * (a + b + c))
    (hd : D ≤ 3 * d) (hv : V ≤ v) (hm : 3 * m ≤ M) :
    floorAt t m d v ≤ (a + b + c) / 3 := by
  unfold floorAt
  linarith only [hgram, hd, mul_le_mul_of_nonneg_left hv (sq_nonneg t),
    mul_le_mul_of_nonneg_left hm ht]

def rho := Real.sqrt 2 / 2

theorem rho_sq : rho ^ 2 = 1 / 2 := by
  unfold rho
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem rho_nonneg : 0 ≤ rho := div_nonneg (Real.sqrt_nonneg _) (by norm_num)

theorem sharp_bound {a b c M : ℝ}
    (hgram : 2 * (3 * rho) * M ≤ 3 + (3 * rho) ^ 2 * 1 + 2 * (a + b + c))
    (hm : 3 * rho ≤ M) :
    1 / 4 ≤ (a + b + c) / 3 ∧ (1 / 4 ≤ a ∨ 1 / 4 ≤ b ∨ 1 / 4 ≤ c) := by
  have h := pooled_bound (d := 1) (mul_nonneg (by norm_num) rho_nonneg)
    hgram (by norm_num) (le_refl 1) hm
  unfold floorAt at h
  have h' : 1 / 4 ≤ (a + b + c) / 3 := by linarith only [h, rho_sq]
  refine ⟨h', ?_⟩
  by_contra! hf
  linarith

/-- End-to-end scalar limit theorem. The binned coin-reference products share the
same reference operator. Only convergence of the rank moments and the indicated
second moments is required, not convergence of cross moments with the reference. -/
theorem sharp_limit [StarModule ℝ A] (x y w : ℕ → Cuts A)
    (hy : ∀ n, (y n).right = (x n).right) (hw : ∀ n, (w n).right = (x n).right)
    (hr : Tendsto (fun n => rankMoment T (x n) + rankMoment T (y n) + rankMoment T (w n))
      atTop (𝓝 (3 * rho)))
    (hd : Tendsto (fun n => T.τ ((x n).left * (x n).left) +
      T.τ ((y n).left * (y n).left) + T.τ ((w n).left * (w n).left)) atTop (𝓝 3))
    (hv : Tendsto (fun n => T.τ ((x n).right * (x n).right)) atTop (𝓝 1))
    {a b c : ℝ}
    (hc : Tendsto (fun n => T.τ ((x n).left * (y n).left) +
      T.τ ((x n).left * (w n).left) + T.τ ((y n).left * (w n).left)) atTop (𝓝 (a+b+c))) :
    1 / 4 ≤ (a+b+c) / 3 ∧ (1 / 4 ≤ a ∨ 1 / 4 ≤ b ∨ 1 / 4 ≤ c) := by
  apply sharp_bound (M := 3 * rho) _ (le_refl _)
  refine le_of_tendsto_of_tendsto' (hr.const_mul (2 * (3 * rho)))
    ((hd.add (hv.const_mul ((3 * rho) ^ 2))).add (hc.const_mul 2)) ?_
  intro n
  have h := add_le_add (add_le_add (binned_dominance T (x n)) (binned_dominance T (y n)))
    (binned_dominance T (w n))
  rw [hy n, hw n] at h
  exact (mul_le_mul_of_nonneg_left h
    (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) rho_nonneg))).trans
    (gram T (left_adjoint (x n)) (left_adjoint (y n)) (left_adjoint (w n))
      (right_adjoint (x n)) (3 * rho))

#print axioms luders
#print axioms projection_gap
#print axioms dominates_meet
#print axioms left_adjoint
#print axioms right_adjoint
#print axioms binned_trace
#print axioms binned_dominance
#print axioms limit_dominance
#print axioms gram
#print axioms pooled_bound
#print axioms rho_sq
#print axioms rho_nonneg
#print axioms sharp_bound
#print axioms sharp_limit

end GaussianNoise.Sequential
