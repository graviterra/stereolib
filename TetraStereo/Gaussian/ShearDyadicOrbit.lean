import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.Linarith

/-!
# Graviterra — cubing has an infinite orbit on every nonconstant function

If a presentation has equal numerator and denominator degree, subtract
their leading coefficient ratio. The resulting nonzero numerator has
different degree from its denominator. Cross-multiplication now separates
all substitutions X ↦ X^(3^i) by ordinary degree alone, over every field.
-/

noncomputable section
namespace Graviterra.Shear.CubicFunction
open Function Polynomial
open scoped nonZeroDivisors
variable {K : Type} [Field K]

local notation "ι" => algebraMap K[X] (RatFunc K)

def variablePower (i : ℕ) : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (g := (ι).comp (expand K (3^i)).toRingHom)
    ((RatFunc.algebraMap_injective K).comp (expand_injective (by positivity : 0 < (3:ℕ)^i)))

theorem variablePower_poly (i : ℕ) (p : K[X]) :
    variablePower i (ι p) = ι (expand K (3^i) p) := by
  rw [variablePower,IsFractionRing.lift_algebraMap]
  rfl

theorem variablePower_C (i : ℕ) (a : K) :
    variablePower i (RatFunc.C a) = RatFunc.C a := by
  rw [← RatFunc.algebraMap_C,variablePower_poly,expand_C]

theorem variablePower_X (i : ℕ) :
    variablePower i (RatFunc.X : RatFunc K) = RatFunc.X ^ (3^i) := by
  rw [← RatFunc.algebraMap_X,variablePower_poly,expand_X,map_pow]

theorem variablePower_zero (z : RatFunc K) : variablePower 0 z = z := by
  obtain ⟨⟨p,q⟩,e⟩ := IsLocalization.surj K[X]⁰ z
  change z * ι q.val = ι p at e
  have hq : ι q.val ≠ 0 := fun hz =>
    mem_nonZeroDivisors_iff_ne_zero.mp q.property
      (RatFunc.algebraMap_injective K (hz.trans (map_zero _).symm))
  apply mul_right_cancel₀ hq
  have he := congrArg (variablePower 0) e
  rw [map_mul,variablePower_poly,variablePower_poly,pow_zero,expand_one,expand_one] at he
  exact he.trans e.symm

def Nonconstant (z : RatFunc K) : Prop := ∀ a, z ≠ RatFunc.C a

theorem shifted (z : RatFunc K) (h : Nonconstant z) :
    ∃ (a : K) (p q : K[X]), p ≠ 0 ∧ q ≠ 0 ∧ p.natDegree ≠ q.natDegree ∧
      (z - RatFunc.C a) * ι q = ι p := by
  obtain ⟨⟨p,d⟩,e⟩ := IsLocalization.surj K[X]⁰ z
  let q := d.val
  change z * ι q = ι p at e
  have hq : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.property
  have ni : ι q ≠ 0 := fun he =>
    hq (RatFunc.algebraMap_injective K (he.trans (map_zero _).symm))
  have nonzero (a : K) : p - C a * q ≠ 0 := by
    intro ht
    apply h a
    apply mul_right_cancel₀ ni
    rw [e,sub_eq_zero.mp ht,map_mul,RatFunc.algebraMap_C]
  by_cases same : p.natDegree = q.natDegree
  · let a := p.leadingCoeff / q.leadingCoeff
    refine ⟨a,p-C a*q,q,nonzero a,hq,?_,?_⟩
    · intro he
      apply leadingCoeff_ne_zero.mpr (nonzero a)
      rw [← coeff_natDegree,he,coeff_sub,coeff_C_mul,coeff_natDegree,
        ← same,coeff_natDegree,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hq),sub_self]
    rw [sub_mul,e,map_sub,map_mul,RatFunc.algebraMap_C]
  exact ⟨0,p,q,by simpa using nonzero 0,hq,same,by simpa using e⟩

theorem orbit_injective {z : RatFunc K} (h : Nonconstant z) :
    Injective (fun i => variablePower i z) := by
  obtain ⟨a,p,q,hp,hq,hd,e⟩ := shifted z h
  have hu (i : ℕ) :
      (variablePower i z - RatFunc.C a) * ι (expand K (3^i) q) = ι (expand K (3^i) p) := by
    simpa only [map_mul,map_sub,variablePower_C,variablePower_poly] using
      congrArg (variablePower i) e
  intro i j same
  have cross : expand K (3^i) p * expand K (3^j) q =
      expand K (3^j) p * expand K (3^i) q := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul,map_mul,← hu,← hu,show variablePower i z = variablePower j z from same]
    exact mul_right_comm _ _ _
  have deg := congrArg natDegree cross
  rw [natDegree_mul ((expand_ne_zero (by positivity)).mpr hp)
    ((expand_ne_zero (by positivity)).mpr hq),
    natDegree_mul ((expand_ne_zero (by positivity)).mpr hp)
      ((expand_ne_zero (by positivity)).mpr hq)] at deg
  simp only [natDegree_expand] at deg
  have dc : (p.natDegree : ℤ) * 3^i + q.natDegree * 3^j =
      p.natDegree * 3^j + q.natDegree * 3^i := by exact_mod_cast deg
  have he : ((p.natDegree : ℤ) - q.natDegree) * (3^i-3^j) = 0 := by linarith only [dc]
  have ne : (p.natDegree : ℤ) - q.natDegree ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd)
  exact (pow_right_strictMono₀ (by decide : (1:ℤ) < 3)).injective
    (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ne))

theorem nonconstant_orbit {z : RatFunc K} (h : Nonconstant z) (i : ℕ) :
    Nonconstant (variablePower i z) := by
  intro a he
  apply h a
  exact (variablePower i).injective (he.trans (variablePower_C i a).symm)

/-- Passing from the generators to every rational function uses cancellation
of the invertible denominator in the endomorphism ring. -/
theorem transport {A : Type} [Ring A] (ρ : RatFunc K →+* A) (i : ℕ) (L : A)
    (hc : ∀ c : K, L * ρ (RatFunc.C c) = ρ (RatFunc.C c) * L)
    (hx : L * ρ RatFunc.X = ρ RatFunc.X^(3^i) * L) (z : RatFunc K) :
    L * ρ z = ρ (variablePower i z) * L := by
  let τ := ρ.comp (variablePower i)
  let P := ρ.comp ι
  let Q := τ.comp ι
  have x : L * P X = Q X * L := by
    change L * ρ RatFunc.X = ρ (variablePower i RatFunc.X) * L
    rw [variablePower_X,map_pow,hx]
  have poly (p : K[X]) : L * P p = Q p * L := by
    induction p using Polynomial.induction_on with
    | C a =>
      change L * ρ (RatFunc.C a) = ρ (variablePower i (RatFunc.C a)) * L
      rw [variablePower_C,hc]
    | add p q hp hq => rw [map_add,map_add,mul_add,add_mul,hp,hq]
    | monomial k a ih =>
      rw [pow_succ,← mul_assoc,map_mul P _ X,map_mul Q _ X,
        ← mul_assoc,ih,mul_assoc,x,mul_assoc]
  obtain ⟨⟨p,q⟩,e⟩ := IsLocalization.surj K[X]⁰ z
  change z * ι q.val = ι p at e
  have hq : ι q.val ≠ 0 := fun hz =>
    mem_nonZeroDivisors_iff_ne_zero.mp q.property
      (RatFunc.algebraMap_injective K (hz.trans (map_zero _).symm))
  change L * ρ z = τ z * L
  apply (IsUnit.map ρ hq.isUnit).mul_right_cancel
  have y : L * ρ (ι q.val) = τ (ι q.val) * L := poly q.val
  rw [mul_assoc, ← map_mul, e, mul_assoc, y, ← mul_assoc (τ z), ← map_mul, e]
  exact poly p

#print axioms transport
#print axioms variablePower_X
#print axioms variablePower_zero
#print axioms shifted
#print axioms orbit_injective
#print axioms nonconstant_orbit

end Graviterra.Shear.CubicFunction
end
