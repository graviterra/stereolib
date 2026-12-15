import TetraStereo.Combinatorics.UniversalOrbitHingeFourSigns
import TetraStereo.Combinatorics.UniversalOrbitGeometrySignSolve

/-!
# Descriptor selection and exact sign-solvability threshold

For a complete pair of free edges take the determinant times that
pair's difference of squared lengths. If neither pair is free,
use the determinant. The selected polynomial works exactly when
a continuous nonvanishing pseudoscalar exists. Its maximal degree
is five. No invariance of the four input windows is assumed.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

open HexagonCage

variable {p q : Fin 4 → V} {a b : ℝ}

open Mirror
variable {e : Width} {ρ σ : Config}

/-- The free pair, if one exists, determines the polynomial factor. -/
def descriptor (e : Width) : Config → ℝ :=
  if 0 < e.a ∧ 0 < e.b then product 1
  else if 0 < e.c ∧ 0 < e.d then product 3
  else vol

theorem descriptor_sign (e : Width) :
    Pseudoscalar mark (locus mark (room e)) (descriptor e) := by
  unfold descriptor
  split_ifs with ab cd
  · exact product_pseudoscalar e swap_one
  · exact product_pseudoscalar e swap_three
  exact volume_pseudoscalar ab cd

private theorem frozen {r s : ℚ} {x y : ℝ} (h : ¬(0 < r ∨ 0 < s))
    (a : |x-1| ≤ r) (b : |y-1| ≤ s) : x^2 - y^2 = 0 := by
  push Not at h
  have xx := sub_eq_zero.mp (abs_nonpos_iff.mp (a.trans (by exact_mod_cast h.1)))
  have yy := sub_eq_zero.mp (abs_nonpos_iff.mp (b.trans (by exact_mod_cast h.2)))
  rw [xx,yy,sub_self]

theorem descriptor_ne (h : ¬ (e.Valid ∧ e.Three)) (u : ρ ∈ locus mark (room e)) :
    descriptor e ρ ≠ 0 := by
  have few : ¬ e.Three := fun t => h ⟨valid_of_mem u.1,t⟩
  have n := vol_ne u.2
  obtain ⟨_,a,b,c,d⟩ := in_room.mp u.1
  unfold descriptor
  split_ifs with ab cd
  · have f : defect (decode ρ) 3 = 0 :=
      frozen (fun t => few (.inl ⟨ab.1,ab.2,t⟩)) c d
    exact mul_ne_zero n ((nonzero u.2).resolve_right (not_not.mpr f))
  · have f : defect (decode ρ) 1 = 0 :=
      frozen (fun t => few (.inr ⟨cd.1,cd.2,t⟩)) a b
    exact mul_ne_zero n ((nonzero u.2).resolve_left (not_not.mpr f))
  exact n

theorem descriptor_iff (e : Width) :
    (∃ f, Pseudoscalar mark (locus mark (room e)) f ∧ ∀ x ∈ locus mark (room e), f x ≠ 0) ↔
      ¬(e.Valid ∧ e.Three) := by
  constructor
  · rintro ⟨f,p,n⟩ h
    obtain ⟨x,u,b⟩ := (Mirror.occurs_iff _ _ _ (fun i => List.mem_finRange i)).mp
      ((Four.occurs_iff e).mpr h)
    exact p.no_bypass n x u b
  exact fun h => ⟨_,descriptor_sign e,fun _ => descriptor_ne h⟩

theorem solve_iff (e : Width) :
    (solve (List.finRange 4) mark (request e)).isSome = true ↔ ¬(e.Valid ∧ e.Three) := by
  rw [Mirror.solve_iff (fun i => List.mem_finRange i)]
  exact descriptor_iff e

theorem complementary (e : Width) :
    (solve (List.finRange 4) mark (request e)).isSome = !(checkM e).out := by
  apply Bool.eq_iff_iff.mpr
  rw [solve_iff,Bool.not_eq_true',← Bool.not_eq_true,(checkM_spec e).1,Four.occurs_iff]

assert_kernel_only descriptor_sign
assert_kernel_only descriptor_ne
assert_kernel_only descriptor_iff
assert_kernel_only solve_iff
assert_kernel_only complementary
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
