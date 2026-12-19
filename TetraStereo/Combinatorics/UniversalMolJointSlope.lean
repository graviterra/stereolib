import TetraStereo.Combinatorics.HexagonRuntimeMeter
import TetraStereo.Combinatorics.UniversalDegree
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Recovering the slope from a bivariate comparison

If the polynomial and its vertical derivative both vanish along the
line, the derivative still defines a nonzero polynomial whenever the
original one does. Its degree falls strictly.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal

abbrev Plane := Expr (Fin 2)

/-- Skip factors of formal degree zero to ensure a strict degree drop. -/
def diffAt (j : Fin 2) : Plane → Plane
  | .var i => if i = j then 1 else 0
  | .rat _ => 0
  | .add a b => .add (diffAt j a) (diffAt j b)
  | .sub a b => .sub (diffAt j a) (diffAt j b)
  | .mul a b =>
      if a.degree = 0 then .mul a (diffAt j b)
      else if b.degree = 0 then .mul (diffAt j a) b
      else .add (.mul (diffAt j a) b) (.mul a (diffAt j b))

theorem degree_drop (j : Fin 2) (e : Plane) :
    (diffAt j e).degree ≤ e.degree - 1 := by
  induction e with
  | var i => rw [diffAt]; split <;> exact le_rfl
  | rat q => exact le_rfl
  | add a b h k | sub a b h k =>
    simp only [diffAt, Expr.degree]
    omega
  | mul a b h k =>
    rw [diffAt]
    split_ifs <;> simp only [Expr.degree] <;> omega

theorem zero_degree (j : Fin 2) (e : Plane) (h : e.degree = 0) (p : Fin 2 → ℝ) :
    (diffAt j e).eval p = 0 := by
  induction e with
  | var i => simp [Expr.degree] at h
  | rat q => simp [diffAt]
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    rw [Expr.degree] at h
    have u : a.degree = 0 := by omega
    have v : b.degree = 0 := by omega
    simp [diffAt,u,ha u,hb v]

theorem chain (e : Plane) {f g : ℝ → ℝ} {s t b : ℝ}
    (a : HasDerivAt f s b) (z : HasDerivAt g t b) :
    HasDerivAt (fun u => e.eval ![f u,g u])
      ((diffAt 0 e).eval ![f b,g b] * s + (diffAt 1 e).eval ![f b,g b] * t) b := by
  induction e with
  | var i =>
    fin_cases i
    · simpa [diffAt] using a
    simpa [diffAt] using z
  | rat q => simpa [diffAt] using hasDerivAt_const b (q:ℝ)
  | add u v h k =>
    convert h.add k using 1
    simp only [diffAt,Expr.eval]
    ring
  | sub u v h k =>
    convert h.sub k using 1
    simp only [diffAt,Expr.eval]
    ring
  | mul u v h k =>
    convert h.mul k using 1
    simp only [diffAt]
    split_ifs with hu hv
    · simp only [Expr.eval,zero_degree _ _ hu]
      ring
    · simp only [Expr.eval,zero_degree _ _ hv]
      ring
    simp only [Expr.eval]
    ring

theorem vertical_dir (e : Plane) (b t : ℝ) :
    HasDerivAt (fun u => e.eval ![b,u]) ((diffAt 1 e).eval ![b,t]) t := by
  simpa using chain e (hasDerivAt_const t b) (hasDerivAt_id' t)

theorem tangent (e : Plane) (x y : ℝ)
    (h : ∀ b : ℝ, e.eval ![b,x+b*y] = 0) (b : ℝ) :
    (diffAt 0 e).eval ![b,x+b*y] + (diffAt 1 e).eval ![b,x+b*y] * y = 0 := by
  have d : HasDerivAt (fun u => x+u*y) y b := by
    simpa using ((hasDerivAt_id' b).mul_const y).const_add x
  have v := chain e (hasDerivAt_id' b) d
  change HasDerivAt (fun u => e.eval ![u,x+u*y]) _ b at v
  rw [funext h] at v
  simpa using v.unique (hasDerivAt_const b (0:ℝ))

theorem transverse (e : Plane) (x y : ℝ)
    (ne : ∃ b t : ℝ, e.eval ![b,t] ≠ 0)
    (h : ∀ b : ℝ, e.eval ![b,x+b*y] = 0) :
    ∃ b t : ℝ, (diffAt 1 e).eval ![b,t] ≠ 0 := by
  obtain ⟨b,t,ht⟩ := ne
  by_contra! z
  apply ht
  have d := vertical_dir e b
  exact (is_const_of_deriv_eq_zero (fun a => (d a).differentiableAt)
    (fun a => (d a).deriv.trans (z b a)) t (x+b*y)).trans (h b)

assert_kernel_only degree_drop
assert_kernel_only zero_degree
assert_kernel_only chain
assert_kernel_only vertical_dir
assert_kernel_only tangent
assert_kernel_only transverse
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
