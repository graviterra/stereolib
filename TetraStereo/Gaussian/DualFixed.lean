import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Graviterra — inversion on a simple field

The fixed field calculation in DUALITY §6 also works inside a larger field.
Only the action on the generator is specified. No degree or normal-form
hypothesis is needed. In particular the ambient automorphism need not have
order two away from the simple field.
-/

noncomputable section
namespace Graviterra.Dual

open IntermediateField
open scoped IntermediateField

variable {B K : Type*} [Field B] [Field K] [Algebra B K]
  (σ : K ≃ₐ[B] K) (t : K) (ht : σ t = t⁻¹)

include ht

theorem inversion_twice {x : K} (hx : x ∈ B⟮t⟯) : σ (σ x) = x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x h => obtain rfl := Set.mem_singleton_iff.mp h; rw [ht, map_inv₀, ht, inv_inv]
  | algebraMap x => rw [σ.commutes, σ.commutes]
  | add _ _ _ _ h k => rw [map_add, map_add, h, k]
  | mul _ _ _ _ h k => rw [map_mul, map_mul, h, k]
  | inv _ _ h => rw [map_inv₀, map_inv₀, h]

theorem fixed_trace {x : K} (hx : x ∈ B⟮t + t⁻¹⟯) : σ x = x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x h =>
    obtain rfl := Set.mem_singleton_iff.mp h
    rw [map_add, map_inv₀, ht, inv_inv, add_comm]
  | algebraMap x => exact σ.commutes x
  | add _ _ _ _ h k => rw [map_add, h, k]
  | mul _ _ _ _ h k => rw [map_mul, h, k]
  | inv _ _ h => rw [map_inv₀, h]

/-- Even the inverse step only uses the trace and the norm. -/
theorem trace_coordinates (hm : t ≠ t⁻¹) {x : K} (hx : x ∈ B⟮t⟯) :
    ∃ a ∈ B⟮t + t⁻¹⟯, ∃ b ∈ B⟮t + t⁻¹⟯, x = a + b*t := by
  have hn : t ≠ 0 := by intro h; apply hm; rw [h, inv_zero]
  have hs := mem_adjoin_simple_self B (t + t⁻¹)
  induction hx using IntermediateField.adjoin_induction with
  | mem x h =>
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨0, zero_mem _, 1, one_mem _, by rw [one_mul, zero_add]⟩
  | algebraMap a =>
    exact ⟨_, IntermediateField.algebraMap_mem _ a, 0, zero_mem _,
      by rw [zero_mul, add_zero]⟩
  | add x y _ _ h k =>
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨c,hc,d,hd,rfl⟩ := k
    exact ⟨a+c, add_mem ha hc, b+d, add_mem hb hd, by ring⟩
  | mul x y _ _ h k =>
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨c,hc,d,hd,rfl⟩ := k
    refine ⟨a*c-b*d, sub_mem (mul_mem ha hc) (mul_mem hb hd),
      a*d+b*c+b*d*(t+t⁻¹), add_mem (add_mem (mul_mem ha hd) (mul_mem hb hc))
        (mul_mem (mul_mem hb hd) hs), ?_⟩
    linear_combination -b*d * mul_inv_cancel₀ hn
  | inv x _ h =>
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    by_cases hz : a + b*t = 0
    · exact ⟨0, zero_mem _, 0, zero_mem _, by rw [hz, inv_zero, zero_mul, add_zero]⟩
    have hσ : σ (a+b*t) = a+b*t⁻¹ := by
      rw [map_add, map_mul, fixed_trace σ t ht ha, fixed_trace σ t ht hb, ht]
    have hne : a+b*t⁻¹ ≠ 0 := hσ ▸ ((map_ne_zero σ).mpr hz)
    have hc : (a+b*t)*(a+b*t⁻¹) ∈ B⟮t + t⁻¹⟯ := by
      have he : (a+b*t)*(a+b*t⁻¹) = a*a+a*b*(t+t⁻¹)+b*b := by
        linear_combination b*b * mul_inv_cancel₀ hn
      rw [he]
      exact add_mem (add_mem (mul_mem ha ha) (mul_mem (mul_mem ha hb) hs)) (mul_mem hb hb)
    let v := ((a+b*t)*(a+b*t⁻¹))⁻¹
    have hv : v ∈ B⟮t + t⁻¹⟯ := inv_mem hc
    refine ⟨v*(a+b*(t+t⁻¹)), mul_mem hv (add_mem ha (mul_mem hb hs)),
      -(v*b), neg_mem (mul_mem hv hb), ?_⟩
    calc
      _ = v * (a+b*t⁻¹) := by
        dsimp only [v]
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]
      _ = _ := by ring

/-- The largest pointwise fixed subfield of the simple extension is generated
by the trace. This applies to the rational function field in particular. -/
theorem fixed_iff (hm : t ≠ t⁻¹) {x : K} (hx : x ∈ B⟮t⟯) :
    σ x = x ↔ x ∈ B⟮t + t⁻¹⟯ := by
  refine ⟨?_, fixed_trace σ t ht⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := trace_coordinates σ t ht hm hx
  intro h
  rw [map_add, map_mul, fixed_trace σ t ht ha, fixed_trace σ t ht hb, ht] at h
  have hb0 : b = 0 := by
    by_contra hn
    exact hm (mul_left_cancel₀ hn (add_left_cancel h)).symm
  rwa [hb0, zero_mul, add_zero]

#print axioms inversion_twice
#print axioms fixed_trace
#print axioms trace_coordinates
#print axioms fixed_iff

end Graviterra.Dual
end
