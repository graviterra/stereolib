import TetraStereo.Combinatorics.UniversalCarbonArithmetic
import TetraStereo.Combinatorics.HexagonNormal

/-!
# Planar E/Z from two specified priority ligands

Use the same directed double-bond vector at both ends. Crossing that
axis with each ligand vector rotates the two transverse components by
the same right angle, at the same scale. Equal directions mean Z and
opposite directions mean E. Neither normal may vanish.

The priority order is an input. The theorem concerns these geometric
conditions and does not assign priorities. It proves the equivalence
between signed proportionality of the normals and two polynomial tests,
coplanarity and the strict sign of the normal scalar product.
-/

namespace TetraStereo.Combinatorics.UniversalStereo

open HexagonStrip Universal UniversalCarbon
open scoped InnerProductSpace

inductive Sense where
  | positive
  | negative
  deriving Repr, DecidableEq

def Sense.accepts : Sense → ℝ → Prop
  | .positive, x => 0 < x
  | .negative, x => x < 0

def Sense.test {α : Type} : Sense → Expr α → Formula α
  | .positive, x => .lt 0 x
  | .negative, x => .lt x 0

theorem Sense.test_iff {α : Type} (s : Sense) (ρ : α → ℝ) (x : Expr α) :
    (s.test x).Holds ρ ↔ s.accepts (x.eval ρ) := by
  cases s <;> simp [test,accepts]

inductive Geometry where
  | Z
  | E
  deriving Repr, DecidableEq

def Geometry.sense : Geometry → Sense
  | .Z => .positive
  | .E => .negative

def Alkene (g : Geometry) (axis left right : V) : Prop :=
  cp axis left ≠ 0 ∧ ∃ t : ℝ, cp axis right = t • cp axis left ∧ g.sense.accepts t

private theorem cp_dot (u v w : V) : ⟪cp u v,w⟫_ℝ = det u v w := by
  simp [cp,det,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

private theorem cp_orth (u v : V) : ⟪cp u v,u⟫_ℝ = 0 := by
  rw [cp_dot]
  unfold det
  ring

private theorem cp_scale (a b : V) (ha : a ≠ 0) (h : cp a b = 0) :
    ∃ t : ℝ, b = t • a := by
  have hd : 0 < ‖a‖^2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hh := cp_norm a b
  rw [h,norm_zero] at hh
  refine ⟨⟪a,b⟫_ℝ/‖a‖^2,?_⟩
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    real_inner_smul_right,real_inner_comm a b]
  field_simp
  nlinarith

private theorem accepts_dot (s : Sense) (a : V) (t : ℝ) (ha : a ≠ 0) :
    s.accepts ⟪a,t • a⟫_ℝ ↔ s.accepts t := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr ha)
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  cases s
  · exact mul_pos_iff_of_pos_right hp
  · exact ⟨fun h => lt_of_not_ge (fun hn => not_lt_of_ge (mul_nonneg hn hp.le) h),
      fun h => mul_neg_of_neg_of_pos h hp⟩

theorem alkene_iff (g : Geometry) (u v w : V) :
    Alkene g u v w ↔ det u v w = 0 ∧ g.sense.accepts ⟪cp u v,cp u w⟫_ℝ := by
  constructor
  · rintro ⟨ha,t,h,ht⟩
    refine ⟨?_,by rw [h,accepts_dot _ _ _ ha]; exact ht⟩
    have he : ⟪cp u w,v⟫_ℝ = 0 := by
      rw [h,real_inner_smul_left,cp_dot]
      unfold det
      ring
    rw [cp_dot] at he
    unfold det at he ⊢
    linarith
  rintro ⟨h,hs⟩
  have ha : cp u v ≠ 0 := by
    intro he
    rw [he,inner_zero_left] at hs
    cases g <;> simp [Geometry.sense,Sense.accepts] at hs
  have hh : cp (cp u v) (cp u w) = 0 := by
    rw [triple_cp,cp_dot,h,cp_orth,zero_smul,zero_smul,sub_zero]
  obtain ⟨t,ht⟩ := cp_scale _ _ ha hh
  rw [ht,accepts_dot _ _ _ ha] at hs
  exact ⟨ha,t,ht,hs⟩

theorem Alkene.nondegenerate {g : Geometry} {u v w : V} (h : Alkene g u v w) :
    u ≠ 0 ∧ cp u v ≠ 0 ∧ cp u w ≠ 0 := by
  refine ⟨?_,h.1,?_⟩
  · rintro rfl
    exact h.1 (by ext i; fin_cases i <;> simp [cp])
  intro e
  have hs := ((alkene_iff g u v w).mp h).2
  rw [e,inner_zero_right] at hs
  cases g <;> simp [Geometry.sense,Sense.accepts] at hs

variable {α : Type}

def crossExpr (u v : Vec α) : Vec α :=
  ![minorExpr u v 1 2,minorExpr u v 2 0,minorExpr u v 0 1]

theorem realize_cross (ρ : α → ℝ) (u v : Vec α) :
    Vec.realize ρ (crossExpr u v) = cp (Vec.realize ρ u) (Vec.realize ρ v) := by
  ext i
  fin_cases i <;> rfl

def alkeneTest (g : Geometry) (u v w : Vec α) : Formula α :=
  .and (.eq (detExpr u v w) 0) (g.sense.test (innerExpr (crossExpr u v) (crossExpr u w)))

theorem alkeneTest_iff (g : Geometry) (ρ : α → ℝ) (u v w : Vec α) :
    (alkeneTest g u v w).Holds ρ ↔ Alkene g (Vec.realize ρ u)
      (Vec.realize ρ v) (Vec.realize ρ w) := by
  simp [alkeneTest,alkene_iff,Sense.test_iff,realize_cross]

assert_kernel_only Sense.test_iff
assert_kernel_only alkene_iff
assert_kernel_only Alkene.nondegenerate
assert_kernel_only alkeneTest_iff

end TetraStereo.Combinatorics.UniversalStereo
