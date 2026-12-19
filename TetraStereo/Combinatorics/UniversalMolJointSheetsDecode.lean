import TetraStereo.Combinatorics.UniversalMolJointSheets
import TetraStereo.Combinatorics.UniversalMolJointMerge

/-!
# One pair of rational polynomials decodes all sheets

The cut polynomial of a vertical section contains all its readings.
On its entire real root set the polynomial a · inverse(a) is the
indicator that a is nonzero. Use these tests to select the first
vanishing comparison derivative with nonzero vertical derivative.
An individual sheet may require an entirely different comparison or
a different derivative order. No ordering of the roots is used.

The vertical section formula filters the roots of the cut polynomial,
which can contain spurious cuts. A decoded point is asserted only at
an accepted reading.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Cell

/-- The rank is unused. We require the reciprocal on every real root. -/
def carrier (f : Graph) (k : ℕ) : RootCode :=
  (cutCoeffs (atIndex f k),0)

variable {f : Graph} {S : Family} {k : ℕ} {p : ℝ × ℝ}

theorem Covers.root (h : Covers f S) (k : ℕ) (hp : p ∈ S) :
    reading k p ∈ realRoots (carrier f k).1 := by
  let g := atIndex f k
  let T := reading k '' (S : Set (ℝ × ℝ))
  have small : T.Countable := (S.finite_toSet.image (reading k)).countable
  have eq (t : ℝ) (_ : t ∈ Set.univ) :
      t ∈ T ↔ g.Holds (Function.update (fun _ => 0) () t) := by
    rw [show Function.update (fun _ : Unit => (0:ℝ)) () t = (fun _ => t) by
      funext u; cases u; simp,atIndex_iff,h]
    exact exists_congr (fun q => and_congr_right fun _ => eq_comm)
  apply (mem_realRoots _ _).mpr
  refine ⟨(cutPolynomial_spec g).1,(cutPolynomial_aeval g _).mpr ?_⟩
  exact Energy.countable_slice_subset () _ small isOpen_univ g eq
    ⟨⟨p,hp,rfl⟩,Set.mem_univ _⟩

def gate (c : RootCode) (a d : Scalar) : Scalar :=
  (1-a * inverse c a) * (d * inverse c d)

theorem gate_eval {c : RootCode} {t : ℝ} (ht : t ∈ realRoots c.1) (a d : Scalar) :
    (gate c a d).eval (fun _ => t) =
      if a.eval (fun _ => t) = 0 ∧ d.eval (fun _ => t) ≠ 0 then 1 else 0 := by
  classical
  simp only [gate,Expr.eval_mul,Expr.eval_sub,inverse_all (c := c) ht]
  by_cases az : a.eval (fun _ => t) = 0
  · by_cases dz : d.eval (fun _ => t) = 0
    · simp [az,dz]
    simp [az,dz]
  simp [az]

def ratio (c : RootCode) (k : ℕ) : List Plane → Scalar
  | [] => 0
  | e::es =>
    let d := freeze k (diffAt 1 e)
    let g := gate c (freeze k e) d
    g * (-freeze k (diffAt 0 e) * inverse c d) + (1-g) * ratio c k es

theorem ratio_spec {c : RootCode} {t y : ℝ} (ht : t ∈ realRoots c.1) (es : List Plane)
    (law : ∀ e ∈ es, e.eval ![(k:ℝ),t] = 0 →
      (diffAt 0 e).eval ![(k:ℝ),t] + (diffAt 1 e).eval ![(k:ℝ),t]*y = 0)
    (hit : ∃ e ∈ es, e.eval ![(k:ℝ),t] = 0 ∧ (diffAt 1 e).eval ![(k:ℝ),t] ≠ 0) :
    (ratio c k es).eval (fun _ => t) = y := by
  classical
  induction es with
  | nil => simp at hit
  | cons e es ih =>
    simp only [ratio,Expr.eval_add,Expr.eval_mul,Expr.eval_neg,Expr.eval_sub,
      gate_eval (c := c) ht,inverse_all (c := c) ht,freeze_eval,Expr.eval_ofNat,Nat.cast_one]
    split
    next good =>
      have g := law e List.mem_cons_self good.1
      rw [eq_neg_of_add_eq_zero_left g,neg_neg,mul_comm _ y,mul_assoc _ _ (_⁻¹),
        mul_inv_cancel₀ good.2]
      ring
    next miss =>
      simp only [zero_mul,zero_add,sub_zero,one_mul]
      apply ih (fun a h => law a (List.mem_cons_of_mem _ h))
      obtain ⟨a,m,g⟩ := hit
      rcases List.mem_cons.mp m with rfl|h
      · exact (miss g).elim
      exact ⟨a,h,g⟩

def slope (f : Graph) (k : ℕ) := ratio (carrier f k) k (jets f)

def intercept (f : Graph) (k : ℕ) : Scalar := .var () - .rat k * slope f k

noncomputable def decoded (f : Graph) (k : ℕ) (t : ℝ) : ℝ × ℝ :=
  ((intercept f k).eval (fun _ => t),(slope f k).eval (fun _ => t))

theorem slope_spec (h : Covers f S) (good : Shared f S k) (hp : p ∈ S) :
    (slope f k).eval (fun _ => reading k p) = p.2 :=
  ratio_spec (c := carrier f k) (h.root k hp) _ (good p hp).1 (good p hp).2

theorem decoded_spec (h : Covers f S) (good : Shared f S k) (hp : p ∈ S) :
    decoded f k (reading k p) = p := by
  rw [decoded,intercept,Expr.eval_sub,Expr.eval_mul,slope_spec h good hp]
  simp [reading]

/-- The family may contain different branches at one probe-independent
intercept or many lines sharing one slope. -/
theorem polynomial_decoder (h : Covers f S) :
    ∃ k : ℕ, k ≤ bound f ∧ ∀ p ∈ S, decoded f k (reading k p) = p := by
  obtain ⟨k,le,ok⟩ := simultaneous h
  exact ⟨k,le,fun _ hp => decoded_spec h ok hp⟩

assert_kernel_only Covers.root
assert_kernel_only gate_eval
assert_kernel_only ratio_spec
assert_kernel_only slope_spec
assert_kernel_only decoded_spec
assert_kernel_only polynomial_decoder

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
