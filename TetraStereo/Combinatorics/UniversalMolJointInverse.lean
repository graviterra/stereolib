import TetraStereo.Combinatorics.UniversalCellAlgebraicRankQuery
import TetraStereo.Combinatorics.UniversalQuantified
import Mathlib.Order.Interval.Set.Infinite

/-!
# Polynomial division on all real roots at once

For a nonzero polynomial P, project the equations P(t)=0, z=u(t)
onto the z-axis. Its image is finite, so every image point is a boundary
point and the cut polynomial annihilates all of them. Remove powers of
z to obtain a relation a + z Q(z) = 0 with nonzero rational a at each
nonzero image point. Then v = −Q(u)/a works wherever u is nonzero.
Returning u v² gives zero at the other roots, in accord with the real
field operation in Lean. Division with a nonzero denominator uses the
separate product theorem.

No factorization, root rank or square-free hypothesis is required.
The resulting expression contains only rational literals and the
original scalar variable.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell Polynomial

def horner {I : Type} (u : Expr I) : List ℚ → Expr I
  | [] => 0
  | a::as => .rat a + u * horner u as

theorem horner_eval {I : Type} (u : Expr I) (q : List ℚ) (ρ : I → ℝ) :
    (horner u q).eval ρ = aeval (u.eval ρ) (readCoeffs q) := by
  induction q with
  | nil => simp [horner,readCoeffs]
  | cons a as ih => simp [horner,readCoeffs,ih]

def denGraph (q : List ℚ) (u : Expr Unit) : Formula Bool :=
  .and (.eq (horner (.var true) q) 0) (.eq (.var false) (u.rename (fun _ => true)))

def denImage (q : List ℚ) (u : Expr Unit) : Formula Unit :=
  (eliminate true (denGraph q u)).rename (fun _ => ())

theorem denImage_iff (q : List ℚ) (u : Expr Unit) (z : ℝ) :
    (denImage q u).Holds (fun _ => z) ↔
      ∃ t : ℝ, aeval t (readCoeffs q) = 0 ∧ z = u.eval (fun _ => t) := by
  simp [denImage,denGraph,Formula.holds_rename,eliminate_iff,Function.comp_def,
    horner_eval,Expr.eval_rename]

theorem den_annihilates {q : List ℚ} {t : ℝ} (h : t ∈ realRoots q) (u : Expr Unit) :
    aeval (u.eval (fun _ => t)) (cutPolynomial (denImage q u)) = 0 := by
  obtain ⟨hn,ht⟩ := (mem_realRoots q t).mp h
  let S := {z : ℝ | (denImage q u).Holds (fun _ => z)}
  have small : S.Finite := by
    refine ((realRoots q).finite_toSet.image (fun x => u.eval (fun _ => x))).subset ?_
    intro z hz
    obtain ⟨x,root,eq⟩ := (denImage_iff q u z).mp hz
    exact ⟨x,(mem_realRoots _ _).mpr ⟨hn,root⟩,eq.symm⟩
  apply cut_at_frontier
  refine ⟨subset_closure ((denImage_iff _ _ _).mpr ⟨t,ht,rfl⟩),?_⟩
  intro hi
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp hi)
  exact Set.Ioo_infinite (ha.trans hb) (small.subset sub)

/-- Strip all factors X before dividing by the first nonzero coefficient.
Trailing zeros are harmless. -/
def tailRecip (u : Expr Unit) : List ℚ → Expr Unit
  | [] => 0
  | a::as => if a = 0 then tailRecip u as else .rat (-(a⁻¹)) * horner u as

theorem tailRecip_spec (u : Expr Unit) (q : List ℚ) (ρ : Unit → ℝ)
    (nz : u.eval ρ ≠ 0) (valid : readCoeffs q ≠ 0)
    (root : aeval (u.eval ρ) (readCoeffs q) = 0) :
    u.eval ρ * (tailRecip u q).eval ρ = 1 := by
  induction q with
  | nil => exact (valid rfl).elim
  | cons a as ih =>
    simp [readCoeffs] at root
    rw [tailRecip]
    split
    next h =>
      subst a
      apply ih
      · intro bad
        simp [readCoeffs,bad] at valid
      simpa [nz] using root
    next h =>
      have ne : (a:ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 from h)
      rw [Expr.eval_mul,horner_eval,Expr.eval,Rat.cast_neg,Rat.cast_inv]
      rw [mul_left_comm,show u.eval ρ * aeval (u.eval ρ) (readCoeffs as) = -(a:ℝ) by
        linarith only [root],neg_mul_neg,inv_mul_cancel₀ ne]

def inverse (c : RootCode) (u : Expr Unit) : Expr Unit :=
  let v := tailRecip u (cutCoeffs (denImage c.1 u))
  u * v * v

theorem inverse_all {c : RootCode} {t : ℝ} (h : t ∈ realRoots c.1) (u : Expr Unit) :
    (inverse c u).eval (fun _ => t) = (u.eval (fun _ => t))⁻¹ := by
  by_cases z : u.eval (fun _ => t) = 0
  · simp [inverse,z]
  have e := tailRecip_spec u (cutCoeffs (denImage c.1 u)) (fun _ => t) z
    (cutPolynomial_spec _).1 (den_annihilates h u)
  simp only [inverse,Expr.eval_mul,e,one_mul]
  apply mul_left_cancel₀ z
  rw [e,mul_inv_cancel₀ z]

theorem inverse_eval {c : RootCode} {t : ℝ} (h : Represents c t) (u : Expr Unit) :
    (inverse c u).eval (fun _ => t) = (u.eval (fun _ => t))⁻¹ :=
  inverse_all h.1 u

theorem inverse_spec {c : RootCode} {t : ℝ} (h : Represents c t) (u : Expr Unit)
    (nz : u.eval (fun _ => t) ≠ 0) :
    u.eval (fun _ => t) * (inverse c u).eval (fun _ => t) = 1 := by
  rw [inverse_eval h,mul_inv_cancel₀ nz]

assert_kernel_only horner_eval
assert_kernel_only denImage_iff
assert_kernel_only den_annihilates
assert_kernel_only tailRecip_spec
assert_kernel_only inverse_all
assert_kernel_only inverse_eval
assert_kernel_only inverse_spec

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
