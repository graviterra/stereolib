import TetraStereo.Combinatorics.UniversalPathStabilizer
import TetraStereo.Combinatorics.UniversalPathExchangeRing
import TetraStereo.Combinatorics.UniversalPathExchangeChain

/-! # A solid patch pins its assignment once the carbon images are fixed -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Exchange
open HexagonStrip Gluing Atlas.Height
open scoped InnerProductSpace

variable {I J : Type} {p : I → V} {q : J → V} {W : Set I}

def MatchesOn (W : Set I) (p : I → V) (q : J → V) (f : I → J) :=
  ∀ i ∈ W, ∀ j ∈ W, table p i j = table q (f i) (f j)

theorem MatchesOn.motion {f : I → J} (h : MatchesOn W p q f) :
    ∃ F : Motion, ∀ i ∈ W, F (p i) = q (f i) := by
  obtain ⟨F,ok⟩ := (motion_iff (p := fun i : W => p i) (q := fun i => q (f i))).mp
    (fun i j => h i i.property j j.property)
  exact ⟨F,fun i hi => ok ⟨i,hi⟩⟩

theorem unique_assignment {f g : I → J} (inj : Function.Injective q)
    (hf : MatchesOn W p q f) (hg : MatchesOn W p q g)
    {o a b c : I} (anchors : ∀ i ∈ [o,a,b,c], i ∈ W ∧ f i = g i)
    (solid : ⟪cp (p a - p o) (p b - p o),p c-p o⟫_ℝ ≠ 0) :
    ∀ i ∈ W, f i = g i := by
  obtain ⟨F,u⟩ := hf.motion
  obtain ⟨G,v⟩ := hg.motion
  have fixes (i : I) (hi : i ∈ [o,a,b,c]) : (G⁻¹ * F) (p i) = p i := by
    obtain ⟨mem,same⟩ := anchors _ hi
    rw [IsometryEquiv.mul_apply,u i mem,same,← v i mem,IsometryEquiv.inv_apply_self]
  have nz : cp (p a - p o) (p b - p o) ≠ 0 := by
    intro e
    exact solid (by rw [e,inner_zero_left])
  have eq := solid_fix nz rfl (fixes o (by simp)) (fixes a (by simp))
    (fixes b (by simp)) (fixes c (by simp)) solid
  intro i h
  apply inj
  rw [← u i h,← v i h,inv_mul_eq_one.mp eq]

assert_kernel_only MatchesOn.motion
assert_kernel_only unique_assignment
end TetraStereo.Combinatorics.UniversalStereo.Path.Exchange
