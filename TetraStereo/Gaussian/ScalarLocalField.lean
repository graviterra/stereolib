import TetraStereo.Gaussian.ScalarLocalInverse

/-!
# Graviterra — every tuple modulo a named predicate detects a field

The field action need only preserve the old diagram. At a fixed class
the predictable coefficients form a subfield containing all globally
visible coefficients. The definition uses endomorphisms of the old
diagram only. No measurable disintegration enters the construction.
-/

noncomputable section
namespace Graviterra.ScalarLocal

open Set Function Hat ScalarTerms ScalarTable Reconstruction
variable {S : Hat.System} [Module ℚ (Space S)] {J : Type} [Fintype J]
  {D : Old (Space S)} {v : J → Space S} {Z : Set (J → Space S)}
  {E : Type} [Field E] {f : E →+* AddMonoid.End (Space S)}

structure Context (D : Old (Space S)) (f : E →+* AddMonoid.End (Space S)) : Prop where
  inside : InAmbient (ambient S) D
  linear : WithLinear D ℚ
  closed : ScalarGenerated.Closed (ambient S) D
  keep : ∀ c, Preserves D (f c)

variable (H : Context D f) (hz : D.has Z)
include H hz

omit [Fintype J] hz in
theorem mul_mem {T : Module.End ℚ (Space S)} (ht : EndPreserves D T) {a b : E}
    (ha : Predicts D Z v (f a)) (hb : T ∘ (f b ∘ v) ∈ Z) :
    T ∘ (f (a*b) ∘ v) ∈ Z := by
  rw [mul_comm,map_mul]
  exact ha _ (comp_keeps ht (H.keep b)) hb

theorem add_mem {T : Module.End ℚ (Space S)} {a b : E}
    (ha : T ∘ (f a ∘ v) ∈ Z) (hb : T ∘ (f b ∘ v) ∈ Z) :
    T ∘ (f (a+b) ∘ v) ∈ Z := by
  have e : T ∘ (f (a+b) ∘ v) = T ∘ (f a ∘ v) + T ∘ (f b ∘ v) := by
    rw [map_add]
    exact funext fun _ => map_add T _ _
  rw [e]
  have o := H.inside hz
  simpa only [zero_sub,sub_neg_eq_add] using
    (ambient S).diff o ha ((ambient S).diff o ((ambient S).zero o) hb)

theorem zero_mem (T : Module.End ℚ (Space S)) (v : J → Space S) :
    T ∘ (f 0 ∘ v) ∈ Z := by
  have e : T ∘ (f 0 ∘ v) = 0 := by
    rw [_root_.map_zero]
    exact funext fun _ => T.map_zero
  rw [e]
  exact (ambient S).zero (H.inside hz)

def field (v : J → Space S) : Subfield E where
  carrier := {a | Predicts D Z v (f a)}
  zero_mem' := fun T _ _ => zero_mem H hz T v
  one_mem' := by
    rw [mem_setOf_eq,map_one]
    exact fun _ _ h => h
  add_mem' := fun {_ _} ha hb T ht h => add_mem H hz (ha T ht h) (hb T ht h)
  neg_mem' := by
    intro a ha T ht h
    have e : T ∘ (f (-a) ∘ v) = 0 - T ∘ (f a ∘ v) := by
      rw [map_neg,zero_sub]
      exact funext fun _ => map_neg T _
    rw [e]
    exact (ambient S).diff (H.inside hz) ((ambient S).zero (H.inside hz)) (ha T ht h)
  mul_mem' := fun {_ _} ha hb T ht h => mul_mem H ht ha (hb T ht h)
  inv_mem' := by
    intro a ha
    by_cases z : a = 0
    · rwa [z,inv_zero,← z]
    refine Predicts.inverse H.inside H.linear H.closed hz (H.keep a) (H.keep a⁻¹) ?_ ha
    intro x
    change (f a⁻¹ * f a) x = x
    rw [← map_mul,inv_mul_cancel₀ z,map_one]
    rfl

theorem mem_field (a : E) : a ∈ field H hz v ↔ Predicts D Z v (f a) := Iff.rfl

theorem coefficients_le (v : J → Space S) : coefficients f D ≤ field H hz v := by
  intro a ha T ht h
  have e : T ∘ (f a ∘ v) = f a ∘ (T ∘ v) := funext fun j => ha T ht (v j)
  rw [e]
  exact H.keep a hz _ h

theorem avoids_excludes {a : E} (h : Avoids D (f a)) (hv : v ∉ Z) :
    a ∉ field H hz v :=
  fun ha => hv (vanishes H.inside H.linear H.closed hz h ha)

#print axioms field
#print axioms mem_field
#print axioms coefficients_le
#print axioms avoids_excludes

end Graviterra.ScalarLocal
end
