import TetraStereo.Gaussian.ProbeSplit
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Tactic.Abel

/-!
# Graviterra — complementary graphs from a field endomorphism

An additive representation of a field and a map intertwining it
with a field endomorphism σ give a probe whose images have slopes
a/σ(a). Equal slopes mean that the ratio is fixed by σ. Distinct
slopes give literal complements in the original additive group.
-/

noncomputable section
namespace Graviterra.Probe

open Set Function

variable {V K : Type} [AddCommGroup V] [Field K]
  {P T : AddMonoid.End V} (ρ : K →+* AddMonoid.End V) (σ : K →+* K)

def slope (σ : K →+* K) (a : K) : K := a / σ a

def line (P T : AddMonoid.End V) (a : K) := window P (ρ a * T)

lemma inverse_action {a : K} (ha : a ≠ 0) (x : V) : ρ a (ρ a⁻¹ x) = x := by
  change (ρ a * ρ a⁻¹) x = x
  rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  rfl

theorem invertible {a : K} (ha : a ≠ 0) : Bijective (ρ a) := by
  refine ⟨fun x y e => ?_,fun x => ⟨_,inverse_action ρ ha x⟩⟩
  have h (x : V) : ρ a⁻¹ (ρ a x) = x := by
    change (ρ a⁻¹ * ρ a) x = x
    rw [← map_mul,inv_mul_cancel₀ ha,map_one]
    rfl
  rw [← h x,e,h]

theorem slope_iff {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    slope σ a = slope σ b ↔ σ (a/b) = a/b := by
  have na : σ a ≠ 0 := (IsUnit.map σ ha.isUnit).ne_zero
  have nb : σ b ≠ 0 := (IsUnit.map σ hb.isUnit).ne_zero
  rw [slope,slope,div_eq_div_iff na nb,map_div₀,div_eq_div_iff nb hb,mul_comm (σ a),eq_comm]

variable (hp : ∀ a x, P (ρ a x) = ρ a (P x))
  (ht : ∀ a x, T (ρ a x) = ρ (σ a) (T x))

include hp ht in
theorem moved {a : K} (ha : a ≠ 0) :
    ρ a '' window P T = line ρ P T (slope σ a) := by
  ext y
  obtain ⟨x,rfl⟩ := (invertible ρ ha).2 y
  rw [(invertible ρ ha).1.mem_set_image]
  change x - P x = T x ↔ ρ a x - P (ρ a x) = ρ (a / σ a) (T (ρ a x))
  have h : σ a ≠ 0 := (IsUnit.map σ ha.isUnit).ne_zero
  rw [hp,ht,← map_sub]
  change _ ↔ ρ a (x - P x) = (ρ (a / σ a) * ρ (σ a)) (T x)
  rw [← map_mul,div_mul_cancel₀ _ h,(invertible ρ ha).1.eq_iff]

variable (s : Split P T)

include s in
theorem separate {a b : K} (ne : a ≠ b) :
    line ρ P T a ∩ line ρ P T b = {0} := by
  ext x
  change (x - P x = ρ a (T x) ∧ x - P x = ρ b (T x)) ↔ x = 0
  constructor
  · rintro ⟨ha,hb⟩
    have hx : T x = 0 := by
      apply (invertible ρ (sub_ne_zero.mpr ne)).1
      rw [map_zero,map_sub]
      exact sub_eq_zero.mpr (ha.symm.trans hb)
    rw [s.test x hx,sub_zero,hx,map_zero] at ha
    exact ha
  rintro rfl
  simp

include s hp in
theorem complementary {a b : K} (ne : a ≠ b) :
    Complements (line ρ P T a) (line ρ P T b) := by
  refine ⟨separate ρ s ne,fun z => ?_⟩
  let w := ρ (a-b)⁻¹ (z - P z - ρ b (T z))
  have hw : P w = 0 := by
    unfold w
    rw [hp,map_sub P,map_sub P,s.pp,hp,s.pt,map_zero,sub_self,sub_zero,map_zero]
  obtain ⟨v,hv⟩ := s.cover w hw
  let x := P v + ρ a w
  have hx : x - P x = ρ a w := by
    unfold x
    rw [map_add,s.pp,hp,hw,map_zero,add_zero,add_sub_cancel_left]
  have tx : T x = w := by
    unfold x
    rw [map_add,s.tp,hv,s.kill (by rw [hp,hw,map_zero]),add_zero]
  refine ⟨x,?_,z-x,?_,by abel⟩
  · change x - P x = ρ a (T x)
    rw [tx,hx]
  change z - x - P (z-x) = ρ b (T (z-x))
  have he : ρ a w - ρ b w = z - P z - ρ b (T z) := by
    change (ρ a - ρ b) w = _
    rw [← map_sub]
    exact inverse_action ρ (sub_ne_zero.mpr ne) _
  rw [map_sub,map_sub,tx,map_sub,sub_sub_sub_comm,hx]
  calc
    _ = (ρ a w - ρ b w) + ρ b (T z) - ρ a w := by rw [he]; abel
    _ = _ := by abel

#print axioms invertible
#print axioms slope_iff
#print axioms moved
#print axioms separate
#print axioms complementary

end Graviterra.Probe
