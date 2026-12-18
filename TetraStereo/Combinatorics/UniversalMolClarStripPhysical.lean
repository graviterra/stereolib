import TetraStereo.Combinatorics.UniversalMolClarStripState
import TetraStereo.Combinatorics.UniversalMolClarReadout

/-! # Maximum physical fibers, without an initial normalization

Normalize all representatives at the same nonzero corner. The
normalization is injective on a family of distinct physical rays,
and the reference coefficient array changes by one common factor.
Thus the extremal description holds for the original coefficients.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv MvPolynomial
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P : Perm I}
  {A : Finset (Perm I)} {c : Perm I → ℂ} {n : ℕ} {U : Fin n → Finset (Sites I)}
  {a : Chart E} {B : Finset Point} {S : Fin n → Finset (Face B)}
  {f : Poly (Sites I)} {x : Bits I}

theorem Extremal.rescale {u : ℂ} (h : Extremal a A (fun T => u * c T) P U S)
    (nu : u ≠ 0) : Extremal a A c P U S := by
  obtain ⟨R,nz,unit,k,w⟩ := h.factors
  refine ⟨h.graph,h.full,h.independent,h.size,R,nz,unit,k,?_⟩
  intro T t
  exact mul_left_cancel₀ nu ((w T t).trans (mul_assoc ..))

omit [Fintype I] in
def normalized (e : Expansion E f) (nz : eval (pt x) f ≠ 0) :
    Expansion E (scaleAt x f) where
  s := e.s
  a T := (eval (pt x) f)⁻¹ * e.a T
  ok := e.ok
  active T t := mul_ne_zero (inv_ne_zero nz) (e.active _ t)
  value z := by
    rw [scaleAt,map_mul,eval_C,e.value z,Finset.mul_sum]
    apply sum_congr rfl
    intro T _
    split <;> simp

theorem physical (G : Solid a B) (cl : ClarNumber E n) (e : Expansion E f) (t : Thin f)
    (nf : f ≠ 0) (s : Finset (Poly (Sites I))) (k : s.card = 2 ^ n) (rays : Distinct s)
    (fiber : ∀ g ∈ s, Thin g ∧ g ≠ 0 ∧ BornEq g f) :
    ∃ (P : Perm I) (U : Fin n → Finset (Sites I)) (S : Fin n → Finset (Face B)),
      Extremal a e.s e.a P U S := by
  obtain ⟨x,nz⟩ := anchor_exists t nf
  have tf : Thin (scaleAt x f) := scaleThin t
  have bf := scaleBased nz
  have eq : BornEq (scaleAt x f) f := scalar_born t nf _ (inv_ne_zero nz)
  have common (g) (m : g ∈ s) :
      eval (pt x) g ≠ 0 ∧ Same (scaleAt x g) (scaleAt x f) := by
    obtain ⟨tg,ng,h⟩ := fiber g m
    exact born_scale tf tg ng bf fun l hl y hy he =>
      (h l hl y hy he).trans (eq l hl y hy he).symm
  have inj : Set.InjOn (scaleAt x) s := by
    intro g hg q hq u
    apply rays g hg q hq (eval (pt x) g * (eval (pt x) q)⁻¹)
    have h := congrArg (fun z => C (eval (pt x) g) * z) u
    simp only [scaleAt,← mul_assoc,← map_mul,mul_inv_cancel₀ (common _ hg).1,map_one,one_mul] at h
    exact h
  have card := (card_image_of_injOn inj).trans k
  have same (g) (m : g ∈ s.image (scaleAt x)) : Based (pt x) g ∧ Thin g ∧ Same g (scaleAt x f) := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp m
    exact ⟨scaleBased (common _ hq).1,scaleThin (fiber _ hq).1,(common _ hq).2⟩
  obtain ⟨P,U,S,h⟩ := attained G cl (normalized e nz) tf bf _ card same
  exact ⟨P,U,S,Extremal.rescale (c := e.a) h (inv_ne_zero nz)⟩

assert_kernel_only physical
end
end TetraStereo.Clar.Hex.Strip
