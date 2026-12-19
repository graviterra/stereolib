import TetraStereo.Combinatorics.UniversalMolValenceAxisTiltPlanar

/-! # Polynomial sectors from four adjusted carrier normals -/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
open HexagonStrip OneCenter Universal.Twist MolDirection UniversalCarbon
open Universal
open MolQuery (PointMap Rows)

open scoped InnerProductSpace

variable {α : Type}

def reverseVec (v : Vec α) : Vec α := scale (.rat (-1)) v

def signVec (g : Geometry) (v : Vec α) := if g = .Z then v else reverseVec v

theorem reverse_eval (ρ : α → ℝ) (v : Vec α) :
    Vec.realize ρ (reverseVec v) = -Vec.realize ρ v := by
  simp [reverseVec,Universal.Expr.eval]

theorem sign_eval (ρ : α → ℝ) (g : Geometry) (v : Vec α) :
    Vec.realize ρ (signVec g v) = adjust g (Vec.realize ρ v) := by
  cases g <;> simp [signVec,adjust,reverse_eval]

def rods (g : Geometry) (a l s r t : Vec α) : Fin 4 → Vec α :=
  ![crossExpr a l,reverseVec (crossExpr a s),signVec g (crossExpr a r),
    signVec (opposite g) (crossExpr a t)]

private theorem four_eval (ρ : α → ℝ) (w x y z : Vec α) :
    (fun i => Vec.realize ρ ((![w,x,y,z] : Fin 4 → Vec α) i)) =
       ![Vec.realize ρ w,Vec.realize ρ x,Vec.realize ρ y,Vec.realize ρ z] := by
  funext i
  fin_cases i <;> rfl

theorem rods_eval (ρ : α → ℝ) (g : Geometry) (a l s r t : Vec α) :
    (fun i => Vec.realize ρ (rods g a l s r t i)) = normals g (Vec.realize ρ a)
      (Vec.realize ρ l) (Vec.realize ρ s) (Vec.realize ρ r) (Vec.realize ρ t) := by
  unfold rods normals
  rw [four_eval,reverse_eval,sign_eval,sign_eval]
  simp only [realize_cross]

theorem normal_orth (g : Geometry) (a l s r t : V) (i : Fin 4) :
    ⟪a,normals g a l s r t i⟫_ℝ = 0 := by
  have h (k : Geometry) (w : V) : ⟪a,adjust k (cp a w)⟫_ℝ = 0 := by
    cases k <;> simp [adjust,transverse]
  fin_cases i
  · exact transverse a l
  · exact (inner_neg_right a (cp a s)).trans (by rw [transverse,neg_zero])
  · exact h g r
  · exact h (opposite g) t

def fourTest (q : ℚ) (g : Geometry) (a l s r t : Vec α) :=
  sector (List.finRange 4) a (rods g a l s r t) q

theorem fourTest_iff (ρ : α → ℝ) (q : ℚ) (g : Geometry) (a l s r t : Vec α) :
    (fourTest q g a l s r t).Holds ρ ↔ Good (Vec.realize ρ a)
      (normals g (Vec.realize ρ a)
        (Vec.realize ρ l) (Vec.realize ρ s) (Vec.realize ρ r) (Vec.realize ρ t)) q := by
  have h (i : Fin 4) : ⟪Vec.realize ρ a,Vec.realize ρ (rods g a l s r t i)⟫_ℝ = 0 := by
    rw [congrFun (rods_eval ρ g a l s r t) i]
    exact normal_orth ..
  rw [fourTest,sector_iff _ List.mem_finRange ρ _ _ _ h,rods_eval]

assert_kernel_only rods_eval
assert_kernel_only normal_orth
assert_kernel_only fourTest_iff

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
