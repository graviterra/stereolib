import TetraStereo.Gaussian.DualSharp
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.NormNum

/-!
# Graviterra — extracting both summands of the adjoint pair

For the algebraic closure construction of ADJOINT-PAIR §3 there is a
direct route to the product. First the fixed square root of -7 forces
an automorphism moving any point to have nontrivial square. Then one
difference, followed by multiplication by a field element, extracts
the first idempotent. No compactness argument is used in this case.
-/

noncomputable section
namespace Graviterra.Dual

variable {F : Type*} [Field F]

/-- The norm of a square root is a fixed square root of a sum of squares. -/
theorem fixed_sum (α : F ≃+* F) (inv : Function.Involutive α)
    (roots : ∀ x : F, ∃ y : F, y^2 = x)
    {i : F} (hi : i^2 = -1) (hα : α i = -i)
    {a b : F} (ha : α a = a) (hb : α b = b) :
    ∃ z : F, α z = z ∧ z^2 = a^2+b^2 := by
  obtain ⟨w,hw⟩ := roots (a+i*b)
  refine ⟨w*α w, by rw [map_mul, inv w, mul_comm], ?_⟩
  rw [mul_pow, ← map_pow, hw, map_add, map_mul, ha, hb, hα]
  linear_combination -b^2 * hi

theorem fixed_minus_one (α : F ≃+* F) (inv : Function.Involutive α)
    (roots : ∀ x : F, ∃ y : F, y^2 = x)
    {s : F} (hs : s^2 = -7) (hs' : α s = s) :
    ∃ i : F, α i = i ∧ i^2 = -1 := by
  obtain ⟨i,hi⟩ := roots (-1)
  have he : (α i)^2 = i^2 := by rw [← map_pow, hi, map_neg, map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact ⟨i,h,hi⟩
  obtain ⟨a,ha,ha'⟩ := fixed_sum α inv roots hi h (map_one α) (map_one α)
  obtain ⟨b,hb,hb'⟩ := fixed_sum α inv roots hi h (show α (1+1) = 1+1 by rw [map_add, map_one]) hs'
  obtain ⟨z,hz,hz'⟩ := fixed_sum α inv roots hi h ha hb
  refine ⟨z,hz,?_⟩
  rw [hz', ha', hb', hs]
  ring

/-- Field obstruction, algebraic step of ADJOINT-PAIR §1.
Surjectivity of squaring suffices. -/
theorem square_moves [CharZero F] (α : F ≃+* F)
    (roots : ∀ x : F, ∃ y : F, y^2 = x)
    {s : F} (hs : s^2 = -7) (hs' : α s = s)
    {c : F} (hc : c ≠ α c) : ∃ a : F, a ≠ α (α a) := by
  by_contra hn
  have inv : Function.Involutive α := fun x =>
    Eq.symm (Classical.byContradiction fun h => hn ⟨x,h⟩)
  obtain ⟨i,hi,hi'⟩ := fixed_minus_one α inv roots hs hs'
  obtain ⟨v,hv⟩ := roots (c - α c)
  have he : (α v)^2 = (i*v)^2 := by
    rw [← map_pow, mul_pow, hv, hi', map_sub, inv c]
    ring
  have hf : v = -v := by
    calc
      v = α (α v) := (inv v).symm
      _ = -v := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
        · rw [h, map_mul, hi, h, ← mul_assoc, ← sq, hi', neg_one_mul]
        · rw [h, map_neg, map_mul, hi, h, mul_neg, neg_neg, ← mul_assoc, ← sq,
            hi', neg_one_mul]
  rw [CharZero.eq_neg_self_iff.mp hf, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hv
  exact hc (sub_eq_zero.mp hv.symm)

namespace Corner

variable {A : Type*} [Ring A] [StarRing A] {f : F →+* A} {q : A}

def joint (Q : Corner f q) (α : F ≃+* F) : Subring A :=
  Subring.closure (Set.range (Q.hidden α) ∪ Set.range (fun x => star (Q.hidden α x)))

theorem joint_eq (Q : Corner f q) (α : F ≃+* F) {a : F} (ha : a ≠ α (α a)) :
    Q.joint α = Q.embed.range := by
  apply le_antisymm
  · apply Subring.closure_le.mpr
    rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩)
    · exact ⟨(x,α x), rfl⟩
    · exact ⟨(α x,x), (Q.embed_adj x (α x)).symm⟩
  · have hx (x : F) : Q.hidden α x ∈ Q.joint α :=
      Subring.subset_closure (Or.inl ⟨x,rfl⟩)
    have hy (x : F) : star (Q.hidden α x) ∈ Q.joint α :=
      Subring.subset_closure (Or.inr ⟨x,rfl⟩)
    have hq : q ∈ Q.joint α := by
      refine Eq.subst (motive := fun x => x ∈ Q.joint α) (Q.extract α a ha) ?_
      exact mul_mem (sub_mem (hx _) (hy _)) (hx _)
    rintro _ ⟨⟨x,y⟩,rfl⟩
    have h := add_mem (mul_mem hq (hx x)) (mul_mem (sub_mem (one_mem _) hq) (hy y))
    change q * Q.embed (x,α x) + (1-q) * star (Q.embed (y,α y)) ∈ Q.joint α at h
    rw [Q.embed_left, Q.embed_adj, sub_mul, one_mul, Q.embed_left] at h
    change q * f x + ((q * f (α y) + (1-q) * star (f y)) - q * f (α y)) ∈ Q.joint α at h
    rw [add_sub_cancel_left] at h
    exact h

/-- The joint ring is the full product of two copies of F, and the
opposite projections belong to it with equal rank. -/
theorem product [CharZero F] (Q : Corner f q) (α : F ≃+* F)
    (roots : ∀ x : F, ∃ y : F, y^2 = x)
    {s : F} (hs : s^2 = -7) (hs' : α s = s)
    {c : F} (hc : c ≠ α c) {R : ScalarAdjoint.Ranked A} (N : Normal R) :
    Function.Injective Q.embed ∧ Q.joint α = Q.embed.range ∧
    q ∈ Q.joint α ∧ (1-q) ∈ Q.joint α ∧ R.rk q = 1/2 ∧ R.rk (1-q) = 1/2 := by
  obtain ⟨a,ha⟩ := square_moves α roots hs hs' hc
  have half := N.half Q
  have hn : q ≠ 0 := by
    intro h
    rw [h, N.zero] at half
    norm_num at half
  have he := Q.joint_eq α ha
  have hq : q ∈ Q.joint α := by
    rw [he]
    refine ⟨(1,0), ?_⟩
    change q * f 1 + (1-q) * star (f 0) = q
    simp
  exact ⟨Q.embed_injective hn, he, hq, sub_mem (one_mem _) hq, half,
    by rw [← Q.adj, R.adj, half]⟩

end Corner

#print axioms fixed_sum
#print axioms fixed_minus_one
#print axioms square_moves
#print axioms Corner.joint_eq
#print axioms Corner.product

end Graviterra.Dual
end
