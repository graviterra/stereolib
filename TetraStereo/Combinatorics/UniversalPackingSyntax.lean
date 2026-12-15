import TetraStereo.Combinatorics.UniversalPackingCode
import TetraStereo.Combinatorics.UniversalStereo
import TetraStereo.Combinatorics.UniversalDecide

/-!
# Local polynomial tests for the signed distance coordinate

A bridge is specified by two retained anchors and two rational squared
lengths. The anchors must be spatially distinct. Extra contacts, bonds and
stereo constraints may be shared freely across bridge sites.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open UniversalStereo UniversalCarbon
variable {J B : Type}

structure Arms (J : Type) where
  a : J
  b : J
  left : ℚ
  right : ℚ

def Arms.Fits (r : Arms J) (p : J → V) (x : V) :=
  p r.b ≠ p r.a ∧ ‖x-p r.a‖^2 = (r.left : ℝ) ∧ ‖x-p r.b‖^2 = (r.right : ℝ)

def Arms.Read (r : Arms J) (p : J → V) (t : ℝ) (x : V) :=
  r.Fits p x ∧ key (p r.a) (p r.b) x = t

theorem Arms.unique {r : Arms J} {p : J → V} {x y : V} {t : ℝ}
    (h : r.Read p t x) (g : r.Read p t y) : x = y :=
  key_injective h.1.1 (h.1.2.1.trans g.1.2.1.symm)
    (h.1.2.2.trans g.1.2.2.symm) (h.2.trans g.2.symm)

variable {α : Type}

def sideTest (e x : Vec α) (w t : Expr α) : Formula α :=
  let z := 1 + sqExpr (minus x e)
  .or (.and (.le 0 w) (.eq z t)) (.and (.lt w 0) (.eq (0-z) t))

theorem sideTest_iff (e x : Vec α) (w t : Expr α) (ρ : α → ℝ) :
    (sideTest e x w t).Holds ρ ↔
    signed (Vec.realize ρ e) (Vec.realize ρ x) (w.eval ρ) = t.eval ρ := by
  by_cases h : 0 ≤ w.eval ρ
  · simp [sideTest,signed,h,not_lt.mpr h]
  simp [sideTest,signed,h,lt_of_not_ge h]

def keyTest (a b x : Vec α) (t : Expr α) : Formula α :=
  let d := minus b a
  let v := minus x a
  let test := fun e => sideTest e v (detExpr v d e) t
  .or (.and (.eq (d 0) 0) (test ![1,0,0]))
      (.and (.not (.eq (d 0) 0)) (test ![0,1,0]))

theorem keyTest_iff (a b x : Vec α) (t : Expr α) (ρ : α → ℝ) :
    (keyTest a b x t).Holds ρ ↔
    key (Vec.realize ρ a) (Vec.realize ρ b) (Vec.realize ρ x) = t.eval ρ := by
  have f : Vec.realize ρ (![1,0,0] : Vec α) = !₂[1,0,0] := by
    ext i; fin_cases i <;> simp
  have g : Vec.realize ρ (![0,1,0] : Vec α) = !₂[0,1,0] := by
    ext i; fin_cases i <;> simp
  have d : ((minus b a) 0).eval ρ = (Vec.realize ρ b - Vec.realize ρ a) 0 := rfl
  simp only [keyTest,Formula.Holds,d,sideTest_iff,eval_detExpr,realize_minus,f,g,key,pole]
  split <;> simp_all

def Arms.test (r : Arms J) (p : J → Vec α) (t : Expr α) (x : Vec α) : Formula α :=
  .and (.lt 0 (sqExpr (minus (p r.b) (p r.a))))
    (.and (.eq (sqExpr (minus x (p r.a))) (.rat r.left))
      (.and (.eq (sqExpr (minus x (p r.b))) (.rat r.right)) (keyTest (p r.a) (p r.b) x t)))

theorem Arms.test_iff (r : Arms J) (p : J → Vec α) (t : Expr α) (x : Vec α) (ρ : α → ℝ) :
    (r.test p t x).Holds ρ ↔ r.Read (fun i => Vec.realize ρ (p i)) (t.eval ρ) (Vec.realize ρ x) := by
  simp [test,Read,Fits,keyTest_iff,and_assoc,sub_ne_zero,sq_pos_iff]
assert_kernel_only Arms.unique
assert_kernel_only Arms.test_iff
end TetraStereo.Combinatorics.Universal.Packing
