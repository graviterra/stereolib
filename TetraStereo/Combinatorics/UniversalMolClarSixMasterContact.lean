import TetraStereo.Combinatorics.UniversalMolClarSixMasterGap

/-! # A compact incidence relation with a distinguished tangent
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {D J : Type*} [TopologicalSpace D] {n : ℕ}
  {U V : D → Boxed n} {Z : D → ℂ}

def divided (u v : Boxed n) (z : ℂ) :=
  (body u).eval z * gap v z - (body v).eval z * gap u z

theorem divided_origin (u v : Boxed n) : divided u v 0 = minor (body u) (body v) 0 1 := by
  rw [divided,gap_zero,gap_zero,minor,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]

theorem divided_mul (u v : Boxed n) (z : ℂ) :
    (conj z-z)*divided u v z = secant (body u) (body v) z (conj z) := by
  rw [divided,mul_sub,mul_left_comm (conj z-z),
      mul_left_comm (conj z-z) ((body v).eval z),gap_mul,gap_mul,secant]
  ring

theorem divided_cont (a : Continuous U) (b : Continuous V) (z : Continuous Z) :
    Continuous (fun x => divided (U x) (V x) (Z x)) :=
  ((eval_cont a z).mul (gap_cont b z)).sub ((eval_cont b z).mul (gap_cont a z))

def Avoid (n : ℕ) (S : Finset ℂ) (z : ℂ) :=
  ¬∃ r : Boxed n × Boxed n, Silent (body r.1) (body r.2) S ∧
    divided r.1 r.2 z = 0 ∧ ∃ i j : Fin (n+1), Pins (body r.1) (body r.2) i j

theorem avoid_open (n : ℕ) (s : Finset J) {W : D → J → ℂ}
    (w : Continuous W) (z : Continuous Z) :
    IsOpen {x | Avoid n (s.image (W x)) (Z x)} := by
  let T := {x : D × (Boxed n × Boxed n) |
    (∀ i : s, secant (body x.2.1) (body x.2.2) (W x.1 i) (conj (W x.1 i)) = 0) ∧
    divided x.2.1 x.2.2 (Z x.1) = 0 ∧
    ∃ i j : Fin (n+1), Pins (body x.2.1) (body x.2.2) i j}
  have e : {x | Avoid n (s.image (W x)) (Z x)} = (Prod.fst '' T)ᶜ := by
    ext x
    apply not_congr
    constructor
    · rintro ⟨r,a,b,h⟩
      exact ⟨(x,r),⟨fun i => a _ (mem_image_of_mem _ i.property),b,h⟩,rfl⟩
    rintro ⟨⟨x,r⟩,⟨a,b,h⟩,rfl⟩
    refine ⟨r,fun t u => ?_,b,h⟩
    obtain ⟨i,g,rfl⟩ := mem_image.mp u
    exact a ⟨i,g⟩
  rw [e]
  rw [isOpen_compl_iff]
  apply isClosedMap_fst_of_compactSpace
  unfold T
  rw [Set.setOf_and,Set.setOf_forall,Set.setOf_and,Set.setOf_exists]
  refine IsClosed.inter (isClosed_iInter fun i =>
    secant_closed continuous_snd.fst continuous_snd.snd
      (((continuous_apply i.val).comp w).comp continuous_fst)) ?_
  refine IsClosed.inter (isClosed_eq (divided_cont continuous_snd.fst continuous_snd.snd
    (z.comp continuous_fst)) continuous_const) (isClosed_iUnion_of_finite fun i => ?_)
  rw [Set.setOf_exists]
  exact isClosed_iUnion_of_finite fun j =>
    pins_closed continuous_snd.fst continuous_snd.snd i j

assert_kernel_only avoid_open
end
end TetraStereo.Clar.Six.Master
