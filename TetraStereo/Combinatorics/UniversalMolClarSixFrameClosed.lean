import TetraStereo.Combinatorics.UniversalMolClarSixFrameBound

/-! # Closed incidence of normalized polynomial planes and probe lists
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {m : ℕ} {D J : Type*} [TopologicalSpace D]
  {U V : D → Boxed m} {Z : D → J → ℂ}

theorem coeff_cont (u : Continuous U) (i : Fin (m+1)) :
    Continuous (fun x => (body (U x)).coeff i.val) := by
  simp only [body_coeff]
  exact Complex.continuous_ofReal.comp (continuous_subtype_val.comp
    ((continuous_apply i).comp u))

theorem pins_closed (u : Continuous U) (v : Continuous V) (i j : Fin (m+1)) :
    IsClosed {x | Pins (body (U x)) (body (V x)) i j} := by
  have e : {x | Pins (body (U x)) (body (V x)) i j} =
      {x | (body (U x)).coeff i = 1} ∩ {x | (body (V x)).coeff j = 1} ∩
      {x | (body (V x)).coeff i = 0} ∩ {x | (body (U x)).coeff j = 0} := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff]
    exact ⟨fun h => ⟨⟨⟨h.left,h.right⟩,h.lower⟩,h.upper⟩,fun h =>
      ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩⟩
  rw [e]
  exact (((isClosed_eq (coeff_cont u i) continuous_const).inter
    (isClosed_eq (coeff_cont v j) continuous_const)).inter
    (isClosed_eq (coeff_cont v i) continuous_const)).inter
    (isClosed_eq (coeff_cont u j) continuous_const)

theorem secant_closed (u : Continuous U) (v : Continuous V) {z : D → ℂ}
    (c : Continuous z) :
    IsClosed {x | secant (body (U x)) (body (V x)) (z x) (conj (z x)) = 0} := by
  have p : Continuous (fun x => conj (z x)) := c.star
  exact isClosed_eq (((eval_cont u c).mul (eval_cont v p)).sub
    ((eval_cont v c).mul (eval_cont u p))) continuous_const

def Bad (m : ℕ) (Z : J → ℂ) :=
  ∃ r : Boxed m × Boxed m,
    (∀ i, secant (body r.1) (body r.2) (Z i) (conj (Z i)) = 0) ∧
    ∃ i j : Fin (m+1), Pins (body r.1) (body r.2) i j

theorem closed_bad (m : ℕ) (J : Type*) : IsClosed {Z : J → ℂ | Bad m Z} := by
  let T := {x : (J → ℂ) × (Boxed m × Boxed m) |
    (∀ i, secant (body x.2.1) (body x.2.2) (x.1 i) (conj (x.1 i)) = 0) ∧
    ∃ i j : Fin (m+1), Pins (body x.2.1) (body x.2.2) i j}
  have e : {Z : J → ℂ | Bad m Z} = Prod.fst '' T := by
    ext Z
    exact ⟨fun ⟨r,h⟩ => ⟨(Z,r),h,rfl⟩,by rintro ⟨⟨W,r⟩,h,rfl⟩; exact ⟨r,h⟩⟩
  rw [e]
  apply isClosedMap_fst_of_compactSpace
  unfold T
  rw [Set.setOf_and,Set.setOf_forall,Set.setOf_exists]
  refine IsClosed.inter (isClosed_iInter fun i =>
    secant_closed continuous_snd.fst continuous_snd.snd
      ((continuous_apply i).comp continuous_fst)) (isClosed_iUnion_of_finite fun i => ?_)
  rw [Set.setOf_exists]
  exact isClosed_iUnion_of_finite fun j =>
    pins_closed continuous_snd.fst continuous_snd.snd i j

assert_kernel_only closed_bad
end
end TetraStereo.Clar.Six.Frame
