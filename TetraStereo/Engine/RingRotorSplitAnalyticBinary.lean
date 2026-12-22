import TetraStereo.Engine.RingRotorSplitAnalyticOrbit

/-!
# Exact one-reading criterion for all infinite binary clocks

Overlap includes equality of the two interior interval endpoints.
An inverse orbit in the covered interval is realized by the forward
infinite response, by the bounded-orbit uniqueness argument.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse
open Set

def identifies (p q : Pair) (x : ℝ) :=
  ∀ S T, Binary p q S → Binary p q T → infoAt S 0 x = infoAt T 0 x → S = T

def prepend (p : Pair) (S : ℕ → Pair) : ℕ → Pair
  | 0 => p
  | n+1 => S n

variable {p q r : Pair} {x : ℝ}

theorem binary_prepend {S : ℕ → Pair} (hr : symbol p q r) (hs : Binary p q S) :
    Binary p q (prepend r S) := by
  intro i
  cases i with
  | zero => exact hr
  | succ n => exact hs n

theorem prepend_value (r : Pair) (S : ℕ → Pair) (hx : 0 < x) :
    infoAt (prepend r S) 0 x = response r x (infoAt S 0 x) := by
  have he : infoAt (prepend r S) 1 x = infoAt S 0 x :=
    shift_value (fun j => by rw [Nat.zero_add,Nat.add_comm 1 j]; rfl)
  rw [unfold_infoAt _ 0 x hx,add,he]
  rfl

namespace Alphabet
variable (h : Alphabet p q x)
include h

theorem realize (ho : response q x (tip p x) ≤ response p x (tip q x))
    {v : ℝ} (hv : v ∈ Icc (tip p x) (tip q x)) :
    ∃ S, Binary p q S ∧ infoAt S 0 x = v := by
  let I := Icc (tip p x) (tip q x)
  have hp := tip_pos p h.hx
  have hq := tip_pos q h.hx
  have hex (a : I) : ∃ r : Pair, ∃ b : I, symbol p q r ∧ response r x b = a := by
    by_cases he : (a:ℝ) ≤ response p x (tip q x)
    · obtain ⟨b,hb,he'⟩ := intermediate_value_Icc h.ordered.le (tail_cont p h.hx hp.le)
        (show (a:ℝ) ∈ Icc _ _ from ⟨(tip_fixed p h.hx).trans_le a.property.1,he⟩)
      exact ⟨p,⟨b,hb⟩,Or.inl rfl,he'⟩
    · obtain ⟨b,hb,he'⟩ := intermediate_value_Icc h.ordered.le (tail_cont q h.hx hp.le)
        (show (a:ℝ) ∈ Icc _ _ from ⟨ho.trans (le_of_not_ge he),
          a.property.2.trans_eq (tip_fixed q h.hx).symm⟩)
      exact ⟨q,⟨b,hb⟩,Or.inr rfl,he'⟩
  choose digit nextState hr hb using hex
  let Z := fun j : ℕ => nextState^[j] (⟨v,hv⟩ : I)
  let S := fun j => digit (Z j)
  let A := fun j => (Z j : ℝ)
  let B := fun j => infoAt S j x
  have hs : Binary p q S := fun j => hr (Z j)
  have ha : orbit S x A := by
    intro j
    unfold S A Z
    rw [Function.iterate_succ_apply']
    exact hb _
  have hb' : orbit S x B := fun i => (unfold_infoAt S i x h.hx).symm
  have haI (i : ℕ) : A i ∈ I := (Z i).property
  exact ⟨S,hs,le_antisymm (h.orbit_le hs hb' ha hp hq (h.bounds hs) haI 0)
    (h.orbit_le hs ha hb' hp hq haI (h.bounds hs) 0)⟩

theorem noncritical (hi : identifies p q x) (hr : symbol p q r) : x ≠ critical r := by
  intro he
  have hp : Binary p q (fun _ => p) := fun _ => Or.inl rfl
  have hq : Binary p q (fun _ => q) := fun _ => Or.inr rfl
  have hh := hi _ _ (binary_prepend hr hp) (binary_prepend hr hq) (by
    rw [he]
    exact invisible_tail 0 0 (by intro j hj; have hj' : j = 0 := Nat.eq_zero_of_le_zero hj
                                 subst j; rfl))
  have hpq : p = q := congrFun hh 1
  exact h.hu.ne (congrArg Pair.u hpq)

theorem separation (hi : identifies p q x) :
    response p x (tip q x) < response q x (tip p x) := by
  by_contra! ho
  have he := (head_strict h.hu h.hv h.hx (tip_pos q h.hx).le).le
  obtain ⟨b,hb,he'⟩ := intermediate_value_Icc h.ordered.le
    (tail_cont q h.hx (tip_pos p h.hx).le)
    (show response p x (tip q x) ∈ Icc _ _ from ⟨ho,he⟩)
  obtain ⟨T,hT,hv⟩ := h.realize ho hb
  have hq : Binary p q (fun _ => q) := fun _ => Or.inr rfl
  have hh := hi _ _ (binary_prepend (r := p) (Or.inl rfl) hq)
    (binary_prepend (r := q) (Or.inr rfl) hT) (by
      rw [prepend_value _ _ h.hx,prepend_value _ _ h.hx,hv,he']
      rfl)
  have hpq : p = q := congrFun hh 0
  exact h.hu.ne (congrArg Pair.u hpq)

theorem binary_iff :
    identifies p q x ↔ x ≠ critical p ∧ x ≠ critical q ∧
      response p x (tip q x) < response q x (tip p x) := by
  refine ⟨fun hi => ⟨h.noncritical hi (Or.inl rfl),h.noncritical hi (Or.inr rfl),
    h.separation hi⟩,?_⟩
  rintro ⟨hp,hq,he⟩ S T hS hT h₀
  have hstep (i : ℕ) (hi : infoAt S i x = infoAt T i x) :
      S i = T i ∧ infoAt S (i+1) x = infoAt T (i+1) x := by
    rw [unfold_infoAt S i x h.hx,unfold_infoAt T i x h.hx] at hi
    change response (S i) x (infoAt S (i+1) x) =
      response (T i) x (infoAt T (i+1) x) at hi
    have ha := (info_pos S (i+1) x h.hx).le
    have hb := (info_pos T (i+1) x h.hx).le
    have hm := (tip_pos p h.hx).le
    rcases hS i with h₁|h₁ <;> rcases hT i with h₂|h₂ <;> rw [h₁,h₂] at hi
    · exact ⟨h₁.trans h₂.symm,tail_inj p h.hx hp ha hb hi⟩
    · have hlt := (tail_mono p h.hx ha (h.bounds hS (i+1)).2).trans_lt
        (he.trans_le (tail_mono q h.hx hm (h.bounds hT (i+1)).1))
      exact (hlt.ne hi).elim
    · have hlt := (tail_mono p h.hx hb (h.bounds hT (i+1)).2).trans_lt
        (he.trans_le (tail_mono q h.hx hm (h.bounds hS (i+1)).1))
      exact (hlt.ne hi.symm).elim
    · exact ⟨h₁.trans h₂.symm,tail_inj q h.hx hq ha hb hi⟩
  have htail (i : ℕ) : infoAt S i x = infoAt T i x := by
    induction i with
    | zero => exact h₀
    | succ i ih => exact (hstep i ih).2
  exact funext (fun i => (hstep i (htail i)).1)
end Alphabet

assert_kernel_only binary_prepend
assert_kernel_only prepend_value
assert_kernel_only Alphabet.realize
assert_kernel_only Alphabet.noncritical
assert_kernel_only Alphabet.separation
assert_kernel_only Alphabet.binary_iff
end TetraStereo.Engine.RingSaddle.Inverse
end
