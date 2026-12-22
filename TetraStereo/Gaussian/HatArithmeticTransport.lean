import TetraStereo.Gaussian.HatArithmeticDiagonal
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Graviterra — transporting a free vector over a local ring

If a linear functional has unit values on both vectors, a single
invertible rank-one modification sends one vector to the other.
Over a local ring any two vectors admitting unit-valued functionals
admit a common one. These facts also apply to the factors of a
nonzero pivot in two mutually reachable tuples.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Extension

open Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

lemma normalized_form (l : V →ₗ[R] R) {u : V} (hu : IsUnit (l u)) :
    ∃ p : V →ₗ[R] R, p u = 1 ∧ ∀ v, IsUnit (l v) → IsUnit (p v) := by
  obtain ⟨a,ha⟩ := hu
  refine ⟨(↑a⁻¹ : R) • l,?_,fun v hv => a⁻¹.isUnit.mul hv⟩
  change (↑a⁻¹ : R) * l u = 1
  rw [← ha,Units.inv_mul]

lemma tilt {u v : V} (l : V →ₗ[R] R) (hu : l u = 1) (hv : IsUnit (l v)) :
    ∃ E : V ≃ₗ[R] V, E u = v := by
  let T : Module.End R V := LinearMap.id + l.smulRight (v-u)
  have ht (x) : T x = x + l x • (v-u) := rfl
  have h (x) : l (T x) = l x * l v := by
    rw [ht,map_add,map_smul,smul_eq_mul,map_sub,hu,mul_sub,mul_one]
    abel
  have hi : Injective T := by
    intro x y e
    have he := congrArg l e
    rw [h,h] at he
    rw [ht,ht,hv.mul_right_cancel he] at e
    exact add_right_cancel e
  have hs : Surjective T := by
    intro y
    obtain ⟨a,ha⟩ := isUnit_iff_forall_dvd.mp hv (l y)
    have he : l (y - a • (v-u)) = a := by
      rw [map_sub,map_smul,smul_eq_mul,map_sub,hu,ha,mul_sub,mul_one,mul_comm (l v)]
      abel
    refine ⟨y-a • (v-u),?_⟩
    rw [ht,he,sub_add_cancel]
  refine ⟨LinearEquiv.ofBijective T ⟨hi,hs⟩,?_⟩
  change T u = v
  rw [ht,hu,one_smul,add_comm,sub_add_cancel]

variable [IsLocalRing R]

lemma fixed_unit {a c : R} (ha : a ≠ 0) (he : a*c = a) : IsUnit c := by
  apply (IsLocalRing.isUnit_or_isUnit_one_sub_self c).resolve_right
  intro hc
  exact ha (hc.mul_right_cancel (by rw [mul_sub,mul_one,he,sub_self,zero_mul]))

lemma plus_nonunit {a : R} (ha : ¬ IsUnit a) : IsUnit (1+a) := by
  rw [← sub_neg_eq_add]
  exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (fun h => ha ((IsUnit.neg_iff _).mp h))

lemma common {u v : V} (l m : V →ₗ[R] R) (hu : l u = 1) (hv : m v = 1) :
    ∃ p : V →ₗ[R] R, p u = 1 ∧ IsUnit (p v) := by
  have e : ∃ q : V →ₗ[R] R, IsUnit (q u) ∧ IsUnit (q v) := by
    by_cases h : IsUnit (l v)
    · exact ⟨l,by rw [hu]; exact isUnit_one,h⟩
    by_cases h' : IsUnit (m u)
    · exact ⟨m,h',by rw [hv]; exact isUnit_one⟩
    refine ⟨l+m,?_,?_⟩
    · rw [LinearMap.add_apply,hu]
      exact plus_nonunit h'
    rw [LinearMap.add_apply,hv,add_comm]
    exact plus_nonunit h
  obtain ⟨q,hq,hr⟩ := e
  obtain ⟨p,hp,h⟩ := normalized_form q hq
  exact ⟨p,hp,h _ hr⟩

theorem carry {u v : V} (l m : V →ₗ[R] R) (hu : IsUnit (l u)) (hv : IsUnit (m v)) :
    ∃ E : V ≃ₗ[R] V, E u = v := by
  obtain ⟨l',hl,_⟩ := normalized_form l hu
  obtain ⟨m',hm,_⟩ := normalized_form m hv
  obtain ⟨p,hp,h⟩ := common l' m' hl hm
  exact tilt p hp h

theorem align (f g : Module.End R V) (l : V →ₗ[R] R) {u : V} {a : R}
    (ha : a ≠ 0) (hl : l (a • u) = a) (hf : g (f (a • u)) = a • u) :
    ∃ (p : V →ₗ[R] R) (E : V ≃ₗ[R] V), p u = 1 ∧ E (a • u) = f (a • u) := by
  have h : IsUnit (l u) := fixed_unit ha (by rwa [map_smul,smul_eq_mul] at hl)
  have h' : IsUnit ((l.comp g) (f u)) := by
    apply fixed_unit ha
    change a * l (g (f u)) = a
    rw [← smul_eq_mul,← map_smul,← map_smul,← map_smul,hf,hl]
  obtain ⟨p,hp,_⟩ := normalized_form l h
  obtain ⟨E,hE⟩ := carry l (l.comp g) h h'
  exact ⟨p,E,hp,by rw [map_smul,map_smul,hE]⟩

#print axioms tilt
#print axioms fixed_unit
#print axioms carry
#print axioms align

end Graviterra.Hat.Arithmetic.Extension
