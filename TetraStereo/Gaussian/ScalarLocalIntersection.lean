import TetraStereo.Gaussian.ScalarLocalClosure
import TetraStereo.Gaussian.HatFunctions

/-!
# Graviterra — global coefficients are the intersection of the local fields

For the intersection it suffices to consider a single input coordinate
and the zero subspace. Preserving the kernels of old endomorphisms
implies commuting with every old involution, by its two eigenspaces.
-/

noncomputable section
namespace Graviterra.ScalarLocal

open Set Function Hat ScalarTerms ScalarTable Reconstruction
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {E : Type} [Field E] {f : E →+* AddMonoid.End (Space S)}

theorem kernel_iff (hd : InAmbient (ambient S) D) (Y : End S) :
    (∀ T ∈ endRing hd, ∀ x, T x = 0 → T (Y x) = 0) ↔ CommutesWith D ℚ Y := by
  constructor
  · intro h
    apply (centralizer hd Y).mp
    intro g hg he
    have a : (1-g) * Y * (1+g) = 0 := by
      apply LinearMap.ext
      intro x
      apply h (1-g) ((endRing hd).sub_mem (endRing hd).one_mem hg)
      have eq : (1-g)*(1+g) = 0 := by
        rw [sub_mul,one_mul,mul_add,mul_one,he,add_comm,sub_self]
      exact DFunLike.congr_fun eq x
    have b : (1+g) * Y * (1-g) = 0 := by
      apply LinearMap.ext
      intro x
      apply h (1+g) ((endRing hd).add_mem (endRing hd).one_mem hg)
      have eq : (1+g)*(1-g) = 0 := by
        rw [add_mul,one_mul,mul_sub,mul_one,he]
        abel
      exact DFunLike.congr_fun eq x
    change Y*g = g*Y
    apply sub_eq_zero.mp
    apply no_two S
    calc
      _ = (1-g)*Y*(1+g) - (1+g)*Y*(1-g) := by noncomm_ring
      _ = 0 := by rw [a,b,sub_self]
  intro h T ht x hx
  rw [h T ht,hx,Y.map_zero]

variable (H : Context D f)
include H

theorem unary_intersection (a : E) :
    a ∈ coefficients f D ↔
      ∀ x : Space S, x ≠ 0 → a ∈ field H (bot_has D) (fun _ : Unit => x) := by
  refine ⟨fun ha _ _ => coefficients_le H _ _ ha,?_⟩
  intro h
  apply (kernel_iff H.inside (asLinear (f a))).mp
  intro T ht x hx
  by_cases z : x = 0
  · rw [z,LinearMap.map_zero,LinearMap.map_zero]
  have hh : Predicts D {0} (fun _ : Unit => x) (f a) := h x z
  exact congrFun (show T ∘ (f a ∘ (fun _ : Unit => x)) = 0 from
    hh T ht (show T ∘ (fun _ : Unit => x) = 0 from funext fun _ => hx)) ()

theorem intersection (a : E) : a ∈ coefficients f D ↔
    ∀ {J : Type} [Fintype J] {Z : Set (J → Space S)} (hz : D.has Z)
      (v : J → Space S), v ∉ Z → a ∈ field H hz v := by
  refine ⟨fun ha {_} [_] {_} hz v _ => coefficients_le H hz v ha,?_⟩
  intro h
  apply (unary_intersection H a).mpr
  exact fun x hx => h _ _ (fun e => hx (congrFun (show (fun _ : Unit => x) = 0 from e) ()))

theorem global_transcendental {a : E} (h : Avoids D (f a)) :
    Transcendental (coefficients f D) a := by
  letI := space_nontrivial S
  obtain ⟨x,hx⟩ := exists_ne (0 : Space S)
  let v := fun _ : Unit => x
  have hv : v ∉ ({0} : Set (Unit → Space S)) := fun e => hx (congrFun (show v = 0 from e) ())
  exact fun alg => avoids_transcendental H (bot_has D) hv h (ascend (coefficients_le H _ v) alg)

def LocalAlgebraic (H : Context D f) : Prop :=
  ∀ {J : Type} [Fintype J] {Z : Set (J → Space S)} (hz : D.has Z)
    (v : J → Space S), v ∉ Z → field H hz v ≤ relative (coefficients f D)

theorem collapse : LocalAlgebraic H ↔
    ∀ a, Avoids D (f a) ↔ Transcendental (coefficients f D) a := by
  constructor
  · intro hl a
    refine ⟨global_transcendental H,?_⟩
    intro tr
    apply (criterion H.inside H.linear H.closed).mpr
    intro J _ Z hz v p
    by_contra hv
    exact tr (mem_relative.mp (hl hz v hv p))
  intro h J _ Z hz v hv a ha
  apply mem_relative.mpr
  by_contra ht
  exact avoids_excludes H hz ((h a).mpr ht) hv ha

#print axioms kernel_iff
#print axioms unary_intersection
#print axioms intersection
#print axioms global_transcendental
#print axioms collapse

end Graviterra.ScalarLocal
end
