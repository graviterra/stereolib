import TetraStereo.Combinatorics.UniversalAtlasCheckBand

/-!
# Rational stereochemical tests from a squared distance table

The determinant of a mixed Gram matrix is the product of two signed
volume determinants. Comparing its strict sign with the two requested
hands tests compatibility up to one common reversal. The diagonal test
rejects a zero volume. The same arithmetic on the two alkene normals
tests exact planarity and the E/Z condition on the supplied ligands.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip
open scoped InnerProductSpace

variable {I : Type} (D : I → I → ℚ)

/-- Each pair specifies the directed difference first minus second. -/
def mixedQ (u v w x y z : I × I) : ℚ :=
  let g := fun a b : I × I => qdot D a.1 a.2 b.1 b.2
  g u x * (g v y * g w z - g v z * g w y) -
  g u y * (g v x * g w z - g v z * g w x) +
  g u z * (g v x * g w y - g v y * g w x)

/-- Dot product of normal vectors of two directed planes. -/
def crossQ (u v x y : I × I) : ℚ :=
  let g := fun a b : I × I => qdot D a.1 a.2 b.1 b.2
  g u x * g v y - g u y * g v x

def senseQ : Sense → ℚ → Bool
  | .positive, x => decide (0 < x)
  | .negative, x => decide (x < 0)

def handQ (x i j k : I) (s : Sense) (y a b c : I) (t : Sense) : Bool :=
  senseQ (if s = t then .positive else .negative)
    (mixedQ D (i,x) (j,x) (k,x) (a,y) (b,y) (c,y))

def alkeneQ (l a b r : I) (g : Geometry) : Bool :=
  let u := (b,a)
  let v := (l,a)
  let w := (r,b)
  decide (mixedQ D u v w u v w = 0) && senseQ g.sense (crossQ D u v u w)

theorem senseQ_iff (s : Sense) (x : ℚ) : senseQ s x = true ↔ s.accepts (x:ℝ) := by
  cases s <;> simp [senseQ,Sense.accepts]

private theorem product_sense (s t : Sense) (u v : ℝ) :
    (if s = t then Sense.positive else Sense.negative).accepts (u*v) ↔
      (s.accepts u ∧ t.accepts v) ∨ (s.accepts (-u) ∧ t.accepts (-v)) := by
  cases s <;> cases t <;>
    simp [Sense.accepts,mul_pos_iff,mul_neg_iff,or_comm]

private theorem cross_inner (u v x y : V) :
    ⟪cp u v,cp x y⟫_ℝ = ⟪u,x⟫_ℝ * ⟪v,y⟫_ℝ - ⟪u,y⟫_ℝ * ⟪v,x⟫_ℝ := by
  simp only [PiLp.inner_apply]
  simp [cp,Fin.sum_univ_succ]
  ring

variable {D} {p : I → V} (h : ∀ i j, ‖p i-p j‖^2 = (D i j:ℝ))
include h

theorem mixedQ_real (u v w x y z : I × I) :
    (mixedQ D u v w x y z : ℝ) =
      det (p u.1-p u.2) (p v.1-p v.2) (p w.1-p w.2) *
      det (p x.1-p x.2) (p y.1-p y.2) (p z.1-p z.2) := by
  simp only [mixedQ,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,qdot_real h,HexagonOrbit.mixed_gram]

theorem crossQ_real (u v x y : I × I) :
    (crossQ D u v x y : ℝ) =
      ⟪cp (p u.1-p u.2) (p v.1-p v.2),cp (p x.1-p x.2) (p y.1-p y.2)⟫_ℝ := by
  simp only [crossQ,Rat.cast_sub,Rat.cast_mul,qdot_real h,cross_inner]

theorem handQ_iff (x i j k : I) (s : Sense) (y a b c : I) (t : Sense) :
    handQ D x i j k s y a b c t = true ↔
      ((Constraint.hand x i j k s).Holds p ∧ (Constraint.hand y a b c t).Holds p) ∨
      ((Constraint.hand x i j k s).Holds (-p) ∧ (Constraint.hand y a b c t).Holds (-p)) := by
  change _ ↔ (s.accepts (volumeAt x p i j k) ∧ t.accepts (volumeAt y p a b c)) ∨
    (s.accepts (volumeAt x (-p) i j k) ∧ t.accepts (volumeAt y (-p) a b c))
  rw [handQ,senseQ_iff,mixedQ_real h,product_sense,volume_neg,volume_neg]
  rfl

theorem alkeneQ_iff (l a b r : I) (g : Geometry) :
    alkeneQ D l a b r g = true ↔ (Constraint.alkene l a b r g).Holds p := by
  have zero (x : ℚ) : x = 0 ↔ (x:ℝ) = 0 := by simp
  simp only [alkeneQ,Bool.and_eq_true,decide_eq_true_eq,zero,mixedQ_real h,senseQ_iff,
    crossQ_real h,Constraint.Holds,alkene_iff,mul_self_eq_zero]

assert_kernel_only senseQ_iff
assert_kernel_only mixedQ_real
assert_kernel_only crossQ_real
assert_kernel_only handQ_iff
assert_kernel_only alkeneQ_iff
end TetraStereo.Combinatorics.UniversalStereo.Atlas
