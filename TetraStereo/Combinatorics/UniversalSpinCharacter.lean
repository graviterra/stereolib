import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic
import TetraStereo.KernelOnly

/-!
# Detecting a change of symmetry by traces

Finite groups, arbitrary finite dimensions, and possibly reducible spaces.  The proof
uses a map of minimum nullity and averaging on the unmatched parts of the two spaces.
-/

noncomputable section
open Module LinearMap TensorProduct

namespace TetraStereo.Combinatorics.SpinCharacter

variable {G V W : Type*} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V]
variable [AddCommGroup W] [Module ℂ W]

/-- Equivariance of a linear map for the same labelled group. -/
def Intertwines (ρ : G →* End ℂ V) (σ : G →* End ℂ W) (f : V →ₗ[ℂ] W) : Prop :=
  ∀ g v, f (ρ g v) = σ g (f v)

private def sandwich (a : End ℂ V) (b : End ℂ W) : End ℂ (V →ₗ[ℂ] W) where
  toFun f := b ∘ₗ f ∘ₗ a
  map_add' f h := by ext; simp
  map_smul' c f := by ext; simp

private theorem trace_sandwich [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (a : End ℂ V) (b : End ℂ W) :
    trace ℂ _ (sandwich a b) = trace ℂ _ a * trace ℂ _ b := by
  let e := dualTensorHomEquiv ℂ V W
  have h : sandwich a b = e.conj (TensorProduct.map (Dual.transpose a) b) := by
    apply LinearMap.ext
    intro f
    obtain ⟨t, rfl⟩ := e.surjective f
    rw [LinearEquiv.conj_apply_apply]
    induction t with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x y =>
      ext v
      simp [sandwich, e, dualTensorHomEquiv, dualTensorHomEquivOfBasis_apply]
      rfl
  rw [h, trace_conj', trace_tensorProduct', trace_transpose']

variable (ρ : G →* End ℂ V) (σ : G →* End ℂ W)

private def avg : End ℂ (V →ₗ[ℂ] W) :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, sandwich (ρ g⁻¹) (σ g)

private theorem avg_apply (f : V →ₗ[ℂ] W) (v : V) :
    avg ρ σ f v = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, σ g (f (ρ g⁻¹ v)) := by
  simp [avg, sandwich, LinearMap.sum_apply]

private theorem avg_map (f : V →ₗ[ℂ] W) : Intertwines ρ σ (avg ρ σ f) := by
  intro g v
  rw [avg_apply, avg_apply, map_smul, map_sum]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun t => ?_
  have hg : ρ g⁻¹ (ρ g v) = v := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  simp [map_mul, Module.End.mul_apply, hg]

private theorem avg_fix (f : V →ₗ[ℂ] W) (hf : Intertwines ρ σ f) :
    avg ρ σ f = f := by
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext v
  rw [avg_apply]
  unfold Intertwines at hf
  simp only [hf, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ hn]

private theorem split (f : V →ₗ[ℂ] W) (hf : Intertwines ρ σ f) :
    ∃ d : W →ₗ[ℂ] V, Intertwines σ ρ d ∧ ∀ v, f (d (f v)) = f v := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let d := s ∘ₗ f.range.subtype.leftInverse
  have hd (v : V) : f (d (f v)) = f v := by
    change f (s (f.range.subtype.leftInverse (f.range.subtype (f.rangeRestrict v)))) = _
    rw [leftInverse_apply_of_inj f.range.ker_subtype]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict v))
  refine ⟨avg σ ρ d, avg_map σ ρ d, fun v => ?_⟩
  have h (g : G) : f (ρ g (d (σ g⁻¹ (f v)))) = f v := by
    rw [hf, ← hf g⁻¹, hd, ← hf g, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avg_apply, map_smul, map_sum]
  simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ hn]

/-- Averaging a test map, then restricting to two unmatched subspaces. -/
private def test (p : End ℂ V) (q : End ℂ W) : End ℂ (V →ₗ[ℂ] W) :=
  sandwich p q ∘ₗ avg ρ σ

private theorem test_apply (p : End ℂ V) (q : End ℂ W) (f : V →ₗ[ℂ] W) (v : V) :
    test ρ σ p q f v = q (avg ρ σ f (p v)) := rfl

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

private theorem trace_test (p : End ℂ V) (q : End ℂ W) :
    trace ℂ _ (test ρ σ p q) = (Fintype.card G : ℂ)⁻¹ •
      ∑ g : G, trace ℂ _ (ρ g⁻¹ ∘ₗ p) * trace ℂ _ (q ∘ₗ σ g) := by
  have h : test ρ σ p q = (Fintype.card G : ℂ)⁻¹ •
      ∑ g : G, sandwich (ρ g⁻¹ ∘ₗ p) (q ∘ₗ σ g) := by
    ext f v
    rw [test_apply, avg_apply, map_smul, map_sum]
    simp [LinearMap.sum_apply, sandwich]
  rw [h, map_smul, map_sum]
  simp only [trace_sandwich]

private theorem test_self (p : End ℂ V) (hp : Intertwines ρ ρ p) (hh : ∀ v, p (p v) = p v)
    (ht : trace ℂ _ (test ρ ρ p p) = 0) : p = 0 := by
  have idempotent : IsIdempotentElem (test ρ ρ p p) := by
    unfold IsIdempotentElem
    ext f v
    have inter : Intertwines ρ ρ (test ρ ρ p p f) := by
      intro g x
      rw [test_apply, test_apply, hp, avg_map ρ ρ f g, hp]
    rw [Module.End.mul_apply, test_apply, avg_fix ρ ρ _ inter]
    simp only [test_apply, hh]
  have hpfix : test ρ ρ p p p = p := by
    ext v
    rw [test_apply, avg_fix ρ ρ _ hp, hh, hh]
  rw [((isProj_range_iff_isIdempotentElem _).mpr idempotent).trace] at ht
  have e := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.cast_eq_zero.mp ht))
  rwa [e, LinearMap.zero_apply, eq_comm] at hpfix

omit [Fintype G] [FiniteDimensional ℂ W] in
private theorem minimal (ρ : G →* End ℂ V) (σ : G →* End ℂ W) :
    ∃ f : V →ₗ[ℂ] W, Intertwines ρ σ f ∧
      ∀ h : V →ₗ[ℂ] W, Intertwines ρ σ h → ker h ≤ ker f → ker f ≤ ker h := by
  classical
  let P := fun n : ℕ => ∃ f : V →ₗ[ℂ] W, Intertwines ρ σ f ∧ finrank ℂ (ker f) = n
  have hP : ∃ n, P n := ⟨_, 0, by intro g v; simp, rfl⟩
  obtain ⟨f, hf, hm⟩ := Nat.find_spec hP
  refine ⟨f, hf, fun h hh hle => ?_⟩
  by_contra hn
  have strict := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hle hn)
  rw [hm] at strict
  exact (Nat.find_min' hP (show P _ from ⟨h, hh, rfl⟩)).not_gt strict

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
private theorem unmatched (f : V →ₗ[ℂ] W) (hf : Intertwines ρ σ f)
    (hm : ∀ h : V →ₗ[ℂ] W, Intertwines ρ σ h → ker h ≤ ker f → ker f ≤ ker h)
    (d : W →ₗ[ℂ] V) (hd : Intertwines σ ρ d) (hi : ∀ v, f (d (f v)) = f v) :
    test ρ σ (1 - d ∘ₗ f) (1 - f ∘ₗ d) = 0 := by
  ext a v
  let q : End ℂ W := 1 - f ∘ₗ d
  let h := q ∘ₗ avg ρ σ a
  have inter : Intertwines ρ σ (f + h) := by
    intro g x
    simp only [h, q, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      Module.End.one_apply, avg_map ρ σ a g, hd g, hf g, map_sub, map_add]
  have kle : ker (f + h) ≤ ker f := by
    intro x hx
    have hx' : f x + (avg ρ σ a x - f (d (avg ρ σ a x))) = 0 := hx
    have eq := congrArg (fun y => f (d y)) hx'
    simp only [map_add, map_sub, map_zero, hi, sub_self, add_zero] at eq
    exact eq
  have hp : v - d (f v) ∈ ker f := by rw [mem_ker, map_sub, hi, sub_self]
  have hh := hm (f + h) inter kle hp
  rw [mem_ker, LinearMap.add_apply, map_sub, hi, sub_self, zero_add] at hh
  exact hh

/-- For arbitrary finite-dimensional complex representations of a finite group,
equality of the traces on all group elements is equivalent to the existence of
a single linear identification respecting the entire labelled action. -/
theorem character_iff_equiv :
    (∀ g, trace ℂ V (ρ g) = trace ℂ W (σ g)) ↔
    ∃ e : V ≃ₗ[ℂ] W, ∀ g v, e (ρ g v) = σ g (e v) := by
  constructor
  · intro hchar
    obtain ⟨f, hf, hm⟩ := minimal ρ σ
    obtain ⟨d, hd, hi⟩ := split ρ σ f hf
    let p : End ℂ V := 1 - d ∘ₗ f
    let q : End ℂ W := 1 - f ∘ₗ d
    have inter : Intertwines ρ ρ p := by
      intro g v
      simp only [p, LinearMap.sub_apply, Module.End.one_apply, comp_apply, hf g, hd g,
        map_sub]
    have pp (v : V) : p (p v) = p v := by
      simp only [p, LinearMap.sub_apply, Module.End.one_apply, comp_apply, map_sub, hi,
        sub_self, sub_zero]
    have htr (g : G) : trace ℂ _ (p ∘ₗ ρ g) = trace ℂ _ (q ∘ₗ σ g) := by
      have e : f ∘ₗ ρ g = σ g ∘ₗ f := LinearMap.ext (hf g)
      unfold p q
      rw [sub_comp, sub_comp, map_sub, map_sub, Module.End.one_eq_id, id_comp,
        Module.End.one_eq_id, id_comp, hchar, comp_assoc, comp_assoc, e,
        ← trace_comp_comm' f (d ∘ₗ σ g), comp_assoc]
    have ht : trace ℂ _ (test ρ ρ p p) = 0 := by
      calc
        _ = trace ℂ _ (test ρ σ p q) := by
          rw [trace_test, trace_test]
          simp only [htr]
        _ = 0 := by rw [unmatched ρ σ f hf hm d hd hi, map_zero]
    have zero := test_self ρ p inter pp ht
    have inj : Function.Injective f := by
      have left (v : V) : d (f v) = v := by
        have h : v - d (f v) = 0 := LinearMap.congr_fun zero v
        exact (sub_eq_zero.mp h).symm
      exact Function.LeftInverse.injective left
    have dim : finrank ℂ V = finrank ℂ W := by
      have one := hchar 1
      rw [map_one ρ, map_one σ, trace_one, trace_one] at one
      exact Nat.cast_injective (R := ℂ) one
    exact ⟨f.linearEquivOfInjective inj dim, hf⟩
  · rintro ⟨e, he⟩ g
    have h : e.conj (ρ g) = σ g := by
      ext w
      obtain ⟨v, rfl⟩ := e.surjective w
      rw [LinearEquiv.conj_apply_apply, he, LinearEquiv.symm_apply_apply]
    rw [← h, trace_conj']

assert_kernel_only character_iff_equiv

end TetraStereo.Combinatorics.SpinCharacter
