import TetraStereo.Gaussian.ShearDyadicLift
import TetraStereo.Gaussian.ScalarResidue

/-!
# Graviterra — evaluating polynomials with dyadic integer coefficients

The quotient image of the finite evaluation is the literal polynomial in
the operator. The two endomorphism rings can be noncommutative. The only
commutations needed are between the given operator and scalar multipliers.
-/

noncomputable section
namespace Graviterra.Shear.DyadicLift
open Dyadic Polynomial Hat Function Filter Topology
variable {S : Hat.System} (B : Dyadic.Alphabet S) (T : Operators S)

lemma stage_commutes (a : Int2) : Commute (Dyadic.stage B a) T := by
  exact funext fun n => (Nat.cast_commute (ev (B.depth n) a).val (T n)).eq

def finiteEval : Int2[X] →+* Operators S :=
  eval₂RingHom' (Dyadic.stage B) T (stage_commutes B T)

lemma finite_C (a : Int2) : finiteEval B T (C a) = Dyadic.stage B a :=
  eval₂_C _ _

lemma finite_X : finiteEval B T X = T := eval₂_X _ _

theorem finite_eq (p : Int2[X]) (n : ℕ) :
    finiteEval B T p n = aeval (T n) (truncate (B.depth n) p) := by
  let f := (Pi.evalRingHom (fun j => AddMonoid.End (S.V j)) n).comp (finiteEval B T)
  let g := (aeval (R := ℤ) (T n)).toRingHom
  refine evaluation (B.depth n) f g ?_ ?_ p
  · intro a
    change finiteEval B T (C a) n = aeval (T n) (C _)
    rw [finite_C, aeval_C]
    change ((ev (B.depth n) a).val : AddMonoid.End (S.V n)) = (repr (B.depth n) a : AddMonoid.End (S.V n))
    rw [repr, Int.cast_natCast]
  change finiteEval B T X n = aeval (T n) X
  rw [finite_X,aeval_X]

def integralEval : Int2[X] →+* AddMonoid.End (Space S) := (liftEnd S).comp (finiteEval B T)

lemma integral_C (a : Int2) : integralEval B T (C a) = integral B a := by
  rw [integralEval,RingHom.comp_apply,finite_C]
  rfl

lemma integral_X : integralEval B T X = liftEnd S T := by
  rw [integralEval,RingHom.comp_apply,finite_X]

lemma integral_commutes (a : Int2) : Commute (integral B a) (liftEnd S T) := by
  rw [← integral_C B T, ← integral_X B T]
  exact (Commute.all _ _).map (integralEval B T)

lemma ordinary_commutes (a : Field2) : Commute (ordinary B a) (liftEnd S T) := by
  have hr : ScalarFractions.Represents (integral B) a (ordinary B a) := by
    intro x y _ e
    rw [← ordinary_base,← map_mul,e,ordinary_base]
  exact ScalarFractions.commutes (integral_unit B) hr (fun b => (integral_commutes B T b).eq)

def fieldEval : Field2[X] →+* AddMonoid.End (Space S) :=
  eval₂RingHom' (ordinary B) (liftEnd S T) (ordinary_commutes B T)

lemma field_C (a : Field2) : fieldEval B T (C a) = ordinary B a := eval₂_C _ _

lemma field_X : fieldEval B T X = liftEnd S T := eval₂_X _ _

lemma field_base (p : Int2[X]) :
    fieldEval B T (p.map (algebraMap Int2 Field2)) = integralEval B T p := by
  have h : (fieldEval B T).comp (mapRingHom (algebraMap Int2 Field2)) = integralEval B T := by
    apply Polynomial.ringHom_ext
    · intro a
      change fieldEval B T ((C a).map _) = _
      rw [map_C, field_C, ordinary_base, integral_C]
    change fieldEval B T (X.map _) = _
    rw [map_X,field_X,integral_X]
  exact DFunLike.congr_fun h p

def Regular : Prop := ∀ p : Int2[X], p ≠ 0 →
  Tendsto (fun n => size (S.V n) (finiteEval B T p n).ker) (along S) (𝓝 0)

lemma integral_bij (h : Regular B T) (p : Int2[X]) (hp : p ≠ 0) :
    Bijective (integralEval B T p) := liftEnd_bijective S _ (h p hp)

#print axioms finite_eq
#print axioms ordinary_commutes
#print axioms field_base
#print axioms integral_bij

end Graviterra.Shear.DyadicLift
end
