import TetraStereo.Combinatorics.UniversalAtlasDot
import TetraStereo.Combinatorics.UniversalAtlasSense

/-!
# Rational length, dot product and bend checks on a distance table

The monotone map x ↦ x |x| removes both square roots in a cosine
without discarding its sign. Open, closed and absent endpoints retain
their usual meaning. Zero vectors cannot define a bend.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip
open scoped InnerProductSpace

def bandQ (b : Band) (x : ℚ) : Bool :=
  (match b.lower with
    | none => true
    | some q => if b.openLeft then decide (q < x) else decide (q ≤ x)) &&
  (match b.upper with
    | none => true
    | some q => if b.openRight then decide (x < q) else decide (x ≤ q))

theorem bandQ_iff (b : Band) (x : ℚ) :
    bandQ b x = true ↔ b.contains (x:ℝ) := by
  obtain ⟨l,r,f,g⟩ := b
  cases l <;> cases r <;> cases f <;> cases g <;> simp [bandQ,Band.contains]

variable {I : Type} (D : I → I → ℚ)

def bondQ (i j : I) (b : Band) : Bool := bandQ b.signed (D i j)

def dotQ (i x j : I) (b : Band) : Bool := bandQ b (qdot D i x j x)

def bendQ (i x j : I) (b : Band) : Bool :=
  let d := D i x * D j x
  let t := qdot D i x j x
  decide (0 < d) && bandQ b.signed (t * |t| / d)

variable {D} {p : I → V} (h : ∀ i j, ‖p i-p j‖^2 = (D i j:ℝ))
include h

theorem bondQ_iff (i j : I) (b : Band) :
    bondQ D i j b = true ↔ (Constraint.bond i j b).Holds p := by
  rw [bondQ,bandQ_iff,← h,Constraint.Holds,← b.signed_iff,abs_of_nonneg (norm_nonneg _),sq]

theorem dotQ_iff (i x j : I) (b : Band) :
    dotQ D i x j b = true ↔ (Constraint.dot i x j b).Holds p := by
  rw [dotQ,bandQ_iff,qdot_real h,Constraint.Holds]

theorem bendQ_iff (i x j : I) (b : Band) :
    bendQ D i x j b = true ↔ (Constraint.bend i x j b).Holds p := by
  let m := ‖p i-p x‖ * ‖p j-p x‖
  have nn : 0 ≤ m := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have sqd : ((D i x * D j x : ℚ):ℝ) = m^2 := by
    rw [Rat.cast_mul,← h,← h]; exact (mul_pow _ _ _).symm
  have pos : 0 < D i x * D j x ↔ 0 < m := by
    rw [← Rat.cast_pos (K := ℝ),sqd]
    exact ⟨fun gt => lt_of_le_of_ne nn (fun e => (sq_pos_iff.mp gt) e.symm),sq_pos_of_pos⟩
  simp only [bendQ,Bool.and_eq_true,decide_eq_true_eq,bandQ_iff,pos,
    Rat.cast_div,Rat.cast_mul (qdot D i x j x),Rat.cast_abs,qdot_real h,sqd,
    Constraint.Holds,Bend]
  change (0 < m ∧ _) ↔ 0 < m ∧ b.contains (⟪p i-p x,p j-p x⟫_ℝ / m)
  rw [← b.signed_iff,abs_div,abs_of_nonneg nn,div_mul_div_comm,sq]

assert_kernel_only bandQ_iff
assert_kernel_only bondQ_iff
assert_kernel_only dotQ_iff
assert_kernel_only bendQ_iff
end TetraStereo.Combinatorics.UniversalStereo.Atlas
