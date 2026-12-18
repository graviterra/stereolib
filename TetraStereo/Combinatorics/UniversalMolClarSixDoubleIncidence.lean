import TetraStereo.Combinatorics.UniversalMolClarSixDoubleRule

/-! # Joint openness for two distinguished divided determinants
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {D J : Type*} [TopologicalSpace D]

theorem optional_closed (b : Bool) {f : D → ℂ} (u : Continuous f) :
    IsClosed {x | b = true → f x = 0} := by
  cases b
  · simp
  simp only [forall_const]
  exact isClosed_eq u continuous_const

theorem safe_open (n : ℕ) (l h : Bool) (s : Finset J)
    {W : D → J → ℂ} {X Y : D → ℂ}
    (w : Continuous W) (a : Continuous X) (b : Continuous Y) :
    IsOpen {x | Safe n l h (s.image (W x)) (X x) (Y x)} := by
  let T := {x : D × (Boxed n × Boxed n) |
    (∀ i : s, secant (body x.2.1) (body x.2.2) (W x.1 i) (conj (W x.1 i)) = 0) ∧
    (l = true → divided x.2.1 x.2.2 (X x.1) = 0) ∧
    (h = true → divided (flip x.2.1) (flip x.2.2) (Y x.1) = 0) ∧
    ∃ i j : Fin (n+1), Pins (body x.2.1) (body x.2.2) i j}
  have e : {x | Safe n l h (s.image (W x)) (X x) (Y x)} = (Prod.fst '' T)ᶜ := by
    ext x
    apply not_congr
    constructor
    · rintro ⟨r,u,t⟩
      exact ⟨(x,r),⟨fun i => u _ (mem_image_of_mem _ i.property),t⟩,rfl⟩
    rintro ⟨⟨x,r⟩,⟨u,t⟩,rfl⟩
    refine ⟨r,fun v j => ?_,t⟩
    obtain ⟨i,g,rfl⟩ := mem_image.mp j
    exact u ⟨i,g⟩
  rw [e,isOpen_compl_iff]
  apply isClosedMap_fst_of_compactSpace
  unfold T
  rw [Set.setOf_and,Set.setOf_forall,Set.setOf_and,Set.setOf_and,Set.setOf_exists]
  refine IsClosed.inter (isClosed_iInter fun i =>
    secant_closed continuous_snd.fst continuous_snd.snd
      (((continuous_apply i.val).comp w).comp continuous_fst)) ?_
  refine IsClosed.inter (optional_closed l (divided_cont continuous_snd.fst continuous_snd.snd
    (a.comp continuous_fst))) ?_
  refine IsClosed.inter (optional_closed h (divided_cont (flip_cont continuous_snd.fst)
    (flip_cont continuous_snd.snd) (b.comp continuous_fst))) (isClosed_iUnion_of_finite fun i => ?_)
  rw [Set.setOf_exists]
  exact isClosed_iUnion_of_finite fun j =>
    pins_closed continuous_snd.fst continuous_snd.snd i j

theorem rule_open (n : ℕ) (l h : Bool) (s : Finset J) :
    IsOpen {Z : J → ℂ | Rule n l h (s.image Z)} := by
  simp only [←safe_iff]
  exact safe_open _ _ _ _ continuous_id continuous_const continuous_const

assert_kernel_only safe_open
assert_kernel_only rule_open
end
end TetraStereo.Clar.Six.Double
